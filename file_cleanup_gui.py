#!/usr/bin/env python3
"""
File Cleanup GUI
=================
A Tkinter front-end for age-based folder cleanup with:

  - two modes (General tab):
      * "Acquisition PC": every file is tracked on its own and deleted once
        it is older than the deletion age (default 42 days).
      * "Processing PC": inside PROJECTS/<email>/, every PROJECT<number>
        (or PROJECT<number>_<name>) folder is one unit, kept >= 90 days after creation and 42 days
        after the last change to anything inside it, then deleted as a
        whole. Anything else in the user folder is a "file issue",
        reported to user and admin, never deleted. See PC_MODES.
  - a flexible, multi-stage email warning schedule before deletion
    (default 14, 7, 3, 1 days on an Acquisition PC, 21, 14, 7, 3, 1 on a
    Processing PC), at most one warning per item per run,
    and a minimum time between the FIRST warning and deletion (default
    14 days, can be switched off) so data found late is never deleted
    without proper notice
  - a confirmation email once data is actually deleted; a warning whose
    email fails is not counted as sent (it is retried next run)
  - ONE admin email per run: the run summary (status tiles with file and
    user counts) followed by the PROJECTS details (who was notified with
    what, per-user figures, folder tables and visualizations)
  - "General" folders (a plain list you manage by hand) get one full,
    unified scan. Any folder anywhere underneath one of them literally
    named "PROJECTS" (case-insensitive) is auto-detected on every
    scan — no separate list to maintain — and *its* immediate
    subfolders are tracked individually: one named like an email
    address (max.mustermann@tu-dresden.de) becomes its own tracked
    "owner" entity, with a concise warning/deletion notification —
    including a small colored folder-size visualization — sent
    straight to that address. Subfolders that aren't email-shaped
    are still watched, just reported to your admin address instead
    (or left untouched, if configured that way). System folders
    (recycle bin, System Volume Information, ...) are always skipped.
  - automatic scheduling on Windows, macOS and Linux (daily, or every N
    minutes/hours) — Scheduling tab, with one sub-tab per OS

Three ways this script runs:

1. GUI mode (default, no arguments): configure everything above,
   preview, run manually.

2. One-shot headless mode (--run): executes a single scan/notify/
   delete pass using the saved config, then exits.

       pythonw.exe file_cleanup_gui.py --run      (Windows)
       python3 file_cleanup_gui.py --run          (Linux/macOS)

   On Linux this is what the systemd timer (Scheduling tab > Linux)
   calls automatically at your chosen time; on macOS it's what the
   launchd job (Scheduling tab > macOS) calls the same way.

3. Background service mode (--background, Windows only): stays
   running invisibly, checks the clock once a minute, and runs a
   scan at the configured time. This is what "Run at Windows login"
   (Scheduling tab > Windows) registers to launch for you.
   If `pystray` + `pillow` are installed, a tray icon lets you
   reopen the settings window or quit; otherwise it just runs
   silently (stop it via Task Manager, or uncheck the box and
   restart).

Multi-stage warnings and the "upcoming" summary figure need repeated
runs to work (the script "counts down" across runs) — so either the
Windows background service or a daily Linux systemd timer / Task
Scheduler --run job is required.
"""

import copy
import json
import math
import os
import re
import stat as stat_module
import subprocess
import sys
import time
import smtplib
import getpass
import socket
import threading
import webbrowser
import tkinter as tk
from concurrent.futures import ThreadPoolExecutor
from tkinter import ttk, filedialog, messagebox, scrolledtext
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from email.mime.application import MIMEApplication
from email.mime.base import MIMEBase
from email import encoders as email_encoders
import base64
from email.utils import formataddr, parseaddr
from pathlib import Path
from datetime import datetime, timedelta

try:
    import winreg  # Windows only
except ImportError:
    winreg = None

try:
    import pystray
    from PIL import Image, ImageDraw
    TRAY_AVAILABLE = True
except ImportError:
    TRAY_AVAILABLE = False

try:
    import keyring
    KEYRING_IMPORTED = True
except ImportError:
    keyring = None
    KEYRING_IMPORTED = False

KEYRING_SERVICE_NAME = "file_cleanup_tool"
KEYRING_ACCOUNT_NAME = "smtp_password"
_keyring_backend_ok = None  # cached per-process; a live probe is a bit heavy to redo constantly


def keyring_backend_available():
    """
    True only if the `keyring` package is importable AND a real, working OS
    credential store is reachable right now — importing successfully is not
    enough, e.g. a headless Linux box with no desktop session/Secret Service
    running will import fine but fail on every actual call. Cached after the
    first check since backend availability won't change mid-run.
    """
    global _keyring_backend_ok
    if _keyring_backend_ok is not None:
        return _keyring_backend_ok
    if not KEYRING_IMPORTED:
        _keyring_backend_ok = False
        return False
    try:
        probe = "__file_cleanup_probe__"
        keyring.set_password(KEYRING_SERVICE_NAME, "__probe_account__", probe)
        ok = keyring.get_password(KEYRING_SERVICE_NAME, "__probe_account__") == probe
        try:
            keyring.delete_password(KEYRING_SERVICE_NAME, "__probe_account__")
        except Exception:
            pass
        _keyring_backend_ok = ok
    except Exception:
        _keyring_backend_ok = False
    return _keyring_backend_ok

CONFIG_PATH = Path.home() / ".file_cleanup_config.json"
STATE_PATH = Path.home() / ".file_cleanup_state.json"
SCHEDULE_STATE_PATH = Path.home() / ".file_cleanup_schedule_state.json"
BACKGROUND_LOG_PATH = Path.home() / ".file_cleanup_background.log"

STARTUP_REG_PATH = r"Software\Microsoft\Windows\CurrentVersion\Run"
STARTUP_VALUE_NAME = "FileCleanupGUI"

SYSTEMD_UNIT_DIR = Path.home() / ".config" / "systemd" / "user"
SYSTEMD_LOG_PATH = Path.home() / ".file_cleanup_systemd.log"
SYSTEMD_SERVICE_NAME = "file-cleanup.service"
SYSTEMD_TIMER_NAME = "file-cleanup.timer"

EMAIL_RE = re.compile(r"^[A-Za-z0-9_.+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}$")

# --- PC modes -------------------------------------------------------------
# "acquisition": the classic behavior — every file is tracked on its own and
#   deleted once it is older than max_age_days.
# "processing": inside each PROJECTS/<email>/ folder, every PROJECT<number>
#   (or PROJECT<number>_<name>) subfolder is ONE unit. It is kept for at least max_age_days after it was
#   created, and for project_extension_days after the last change to anything
#   inside it; then the whole folder is deleted at once. Anything else inside
#   PROJECTS/<email>/ (differently named folders, loose files) is reported to
#   the user and the admin as a "file issue" and never deleted.
PC_MODES = ("acquisition", "processing")
PC_MODE_LABELS = {"acquisition": "Acquisition PC", "processing": "Processing PC"}
MODE_DEFAULTS = {
    "acquisition": {"max_age_days": 42, "warning_offsets_days": [14, 7, 3, 1]},
    "processing": {"max_age_days": 90, "project_extension_days": 42,
                   "warning_offsets_days": [21, 14, 7, 3, 1]},
}
# PROJECT0, PROJECT1, project2, Project3, ... (any capitalization), optionally
# followed by "_" and a name: PROJECT1_Test1, PROJECT4_Zebrafish.
PROJECT_FOLDER_RE = re.compile(r"^PROJECT\d+(_.+)?$", re.IGNORECASE)
# Loose files at the user-folder level that are never reported as file issues
# (system clutter the OS creates on its own).
NAMING_IGNORED_FILES = {".ds_store", "thumbs.db", "desktop.ini", "icon\r", ".localized"}
NAMING_REMINDER_DAYS = 7  # a file issue is re-sent to the user at most this often


# Colour of the folder bars: red "due" = deletion in less than DUE_SOON_DAYS
# (or already past); orange "upcoming" = from the FIRST warning (the largest
# warning offset, set on the Scheduling tab) until then; green = later.
DUE_SOON_DAYS = 7
_UPCOMING_DAYS = 14  # = the first warning; updated from the settings of each run


def set_upcoming_days(cfg):
    """Remembers the first warning (largest offset) for the colour labels."""
    global _UPCOMING_DAYS
    try:
        offs = [int(d) for d in cfg.get("warning_offsets_days", [])]
    except (TypeError, ValueError):
        offs = []
    _UPCOMING_DAYS = max(offs) if offs else 0


def upcoming_label(html=False):
    """'upcoming (≤ 14 days)' — follows the first warning."""
    return f"upcoming (≤ {_UPCOMING_DAYS} days)"


def band_status(days_until):
    """(word, colour) for the small status under a deletion date, in the same
    colours as the bars: red 'Due' (< 1 week), orange 'Upcoming' (from the
    first warning), green otherwise."""
    if days_until < DUE_SOON_DAYS:
        return "Due", "#c0392b"
    if _UPCOMING_DAYS and days_until <= _UPCOMING_DAYS:
        return "Upcoming", "#d9822b"
    return "Not scheduled for deletion", "#2e8b57"


def due_label(html=False):
    return "due (&lt; 1 week)" if html else "due (< 1 week)"


def min_notice_days(cfg):
    """Minimum days between the first warning and deletion (0 when the tick box is off)."""
    if not cfg.get("min_notice_enabled", True):
        return 0
    try:
        return max(0, int(cfg.get("min_notice_days", 14)))
    except (TypeError, ValueError):
        return 14


def pc_mode(cfg):
    m = str(cfg.get("pc_mode", "acquisition")).lower()
    return m if m in PC_MODES else "acquisition"

DEFAULT_CONFIG = {
    "system_name": "",  # optional label shown in run summaries and every email subject
    "folder_tree_max_children": 5,   # how many subfolders to list per level in folder-size
                                      # breakdowns of overdue files
    "folder_tree_max_depth": 3,      # how many levels deep those folder-size breakdowns expand
    "scan_drives_in_parallel": True,  # different drives/shares are scanned at the same time
    "scan_workers": 4,       # threads used for the per-file stat() calls during a scan; 1 = fully
                              # sequential (the old behavior). Helps most on network shares, where
                              # stat() latency, not CPU, is the bottleneck.
    "folders": [],           # plain "General" folders, watched as one group. Any folder anywhere
                              # underneath one of them literally named "PROJECTS" (case-insensitive)
                              # is auto-detected — no separate list to maintain — and its own immediate
                              # subfolders are handled exactly as before: one named like an email
                              # address becomes its own tracked owner entity, emailed individually.
    "ignore_unassigned_projects_folders": False,  # if True, non-email subfolders are left fully untouched
    "excluded_folders": [],  # folder names (e.g. an email address) or full paths
                             # that are never deleted or emailed about; shown to the admin in magenta
    "pc_mode": "acquisition",  # "acquisition" or "processing" (see PC_MODES above)
    "max_age_days": 42,        # Acquisition PC: file age limit. Processing PC: minimum time a
                               # PROJECT folder is kept after it was created.
    "project_extension_days": 42,  # Processing PC only: a PROJECT folder is also kept this long
                                   # after the last change to any file/folder inside it
    "cleanup_empty_folders": True,  # remove subfolders left empty after deletion (never the root itself)
    "warning_offsets_days": [14, 7, 3, 1],
    "min_notice_enabled": True,  # the tick box in front of "Minimum time between first warning..."
    "min_notice_days": 14,  # nothing is deleted sooner than this many days after the FIRST warning
                            # email about it — data found late gets its deletion date moved back
    "smtp_server": "smtp.your-domain.example",
    "smtp_port": 587,
    "use_ssl": True,
    "smtp_user": "",
    "smtp_password": "",
    "smtp_password_in_keyring": False,  # internal bookkeeping — always recomputed by save_config
    "mail_from": "",
    "mail_to": "",  # admin address(es), comma-separated
    "delete_outside_projects": False,  # SAFETY: if False (default), only files inside detected
                                       # PROJECTS folders are ever deleted; everything else in the
                                       # General folders is scanned and reported, never touched
    "cc_admin_on_project_emails": True,  # "Report PROJECTS users to the admin": a PROJECTS details
                                         # section (who was notified, with what; per-user figures)
                                         # is added to the run summary email — instead of a CC of
                                         # every owner email. If the run summary is off, it goes
                                         # out on its own, and only when something new happened.
    "send_admin_summary": True,  # one admin email after every run (summary + PROJECTS details)
    "admin_summary_mode": "news",  # "every_run" | "news" (only when something happened) | "weekly"
    "admin_summary_weekday": 0,    # weekly mode: 0 = Monday ... 6 = Sunday
    "send_general_folder_emails": False,  # separate admin warning/deletion emails for the General
                                          # folders — off by default, the run summary covers them
    "notify_min_enabled": True,     # the "Ignore files smaller than …" checkbox
    "notify_min_file_size_kb": 50,  # files smaller than this are left out of notification emails
                                    # (still tracked and deleted on schedule, and shown in the
                                    # Visualization tab / run summary) — keeps .DS_Store etc. out
    "dry_run_sends_email": False,  # if True, Preview (Dry Run) sends real test emails, deletes nothing
    "dry_run_admin_email": False,  # if True (and the above is off), Preview sends the admin emails only
    "queue_emails_instead_of_sending": False,  # if True, real emails are saved to a local queue
                                                # instead of sent — for exporting to another machine
    "run_at_startup": False,  # Windows only
    "schedule_mode": "daily",          # "daily" = once a day at scan_time; "interval" = every N units
    "schedule_interval": 30,           # used when schedule_mode == "interval"
    "schedule_interval_unit": "minutes",  # "minutes" or "hours"
    "scan_time": "07:00",     # HH:MM, shared by Windows background loop and Linux timer
    "scheduled_dry_run": False,  # if True, unattended scheduled runs (--run / background) never delete
    "log_position": "right",  # "right" (default) or "bottom": where the Log/Results/Visualization
                              # pane sits; always saved (not covered by "Remember")
    "paused": False,  # if True, unattended runs (--run / background) do nothing at all; manual Run Now
                       # still works. Deliberately NOT covered by any "Remember" checkbox — pause state
                       # should never silently reset just because a section isn't being remembered.
    "remember": {             # one "Remember" checkbox per tab, all on by default
        "general": True,
        "scheduling": True,
        "performance": True,
        "email": True,
    },
}

# Which config keys each tab's "Remember" checkbox governs. If a tab's
# checkbox is unticked, these keys are reset to their default before saving,
# so nothing from that tab survives to the next launch. ("paused" is
# deliberately in none of them — pause state should never silently reset.)
REMEMBER_TAB_KEYS = {
    "general": [
        "pc_mode", "system_name", "folder_tree_max_children", "folder_tree_max_depth", "folders",
        "cc_admin_on_project_emails", "ignore_unassigned_projects_folders", "delete_outside_projects",
        "excluded_folders", "notify_min_enabled", "notify_min_file_size_kb",
    ],
    "scheduling": [
        "max_age_days", "project_extension_days", "cleanup_empty_folders", "warning_offsets_days",
        "min_notice_enabled", "min_notice_days",
        "run_at_startup", "scan_time", "scheduled_dry_run",
        "schedule_mode", "schedule_interval", "schedule_interval_unit",
    ],
    "performance": ["scan_workers", "scan_drives_in_parallel"],
    "email": [
        "smtp_server", "smtp_port", "use_ssl", "smtp_user", "smtp_password",
        "mail_from", "mail_to", "send_admin_summary", "admin_summary_mode", "admin_summary_weekday",
        "dry_run_sends_email", "dry_run_admin_email",
        "send_general_folder_emails", "queue_emails_instead_of_sending",
    ],
}
REMEMBER_TAB_LABELS = {"general": "General", "scheduling": "Scheduling",
                       "performance": "Performance", "email": "Email"}


def _remember_flags(cfg):
    """Per-tab Remember flags, also understanding the older per-section
    flags (folders/projects/age/warnings/scheduling/email) from settings
    files saved by earlier versions."""
    old = cfg.get("remember", {}) or {}
    if "general" in old or "performance" in old:
        return {k: bool(old.get(k, True)) for k in REMEMBER_TAB_KEYS}
    return {
        "general": bool(old.get("folders", True) and old.get("projects", True)),
        "scheduling": bool(old.get("age", True) and old.get("warnings", True) and old.get("scheduling", True)),
        "performance": True,
        "email": bool(old.get("email", True)),
    }


# --------------------------------------------------------------------------
# Config / state persistence
# --------------------------------------------------------------------------

def _atomic_write_json(path, data):
    """
    Writes JSON crash-safely: to a temp file first, fsync'd, then renamed into
    place. os.replace() is atomic on both POSIX and Windows, so a process that
    dies mid-write leaves either the old file intact or the new one complete —
    never a truncated/corrupted file in between.

    Permissions are tightened to owner-only (0o600) right after writing. This
    is meaningful protection on Linux/macOS (blocks other local user accounts
    from reading the file at all); on Windows os.chmod has limited effect on
    NTFS ACLs, so the practical protection there mostly comes from the user's
    profile folder already being private by default.
    """
    tmp_path = path.with_name(path.name + ".tmp")
    with open(tmp_path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp_path, path)
    try:
        os.chmod(path, 0o600)
    except OSError:
        pass


def load_config():
    if CONFIG_PATH.exists():
        try:
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                cfg = json.load(f)
            merged = copy.deepcopy(DEFAULT_CONFIG)
            merged.update(cfg)
            if merged.get("smtp_password_in_keyring"):
                if keyring_backend_available():
                    try:
                        merged["smtp_password"] = keyring.get_password(
                            KEYRING_SERVICE_NAME, KEYRING_ACCOUNT_NAME
                        ) or ""
                    except Exception:
                        merged["smtp_password"] = ""
                else:
                    merged["smtp_password"] = ""
                if not merged["smtp_password"]:
                    # saved in the OS credential store, but this Python can't read it
                    # (e.g. a different Python/conda environment without `keyring`)
                    merged["_password_unreadable"] = True
            set_upcoming_days(merged)
            return merged
        except (json.JSONDecodeError, OSError):
            pass
    return copy.deepcopy(DEFAULT_CONFIG)


def save_config(cfg):
    """
    Writes settings to disk. The SMTP password is routed through the OS
    keychain (via `keyring`) when a real backend is available, so the JSON
    file itself never contains the plaintext password — only a flag saying
    where to look it up. When no keychain backend is usable (package not
    installed, or no Secret Service/Keychain reachable — common on a headless
    Linux box), it falls back to storing the password directly in the JSON
    file, which is then permission-locked to owner-only by _atomic_write_json.
    """
    cfg_to_write = {k: v for k, v in cfg.items() if not k.startswith("_")}
    password = cfg_to_write.get("smtp_password", "")

    if keyring_backend_available():
        if password:
            try:
                keyring.set_password(KEYRING_SERVICE_NAME, KEYRING_ACCOUNT_NAME, password)
                cfg_to_write["smtp_password"] = ""
                cfg_to_write["smtp_password_in_keyring"] = True
            except Exception:
                cfg_to_write["smtp_password_in_keyring"] = False
        else:
            try:
                keyring.delete_password(KEYRING_SERVICE_NAME, KEYRING_ACCOUNT_NAME)
            except Exception:
                pass
            cfg_to_write["smtp_password_in_keyring"] = False
    else:
        cfg_to_write["smtp_password_in_keyring"] = False

    _atomic_write_json(CONFIG_PATH, cfg_to_write)


def load_state():
    if STATE_PATH.exists():
        try:
            with open(STATE_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except (json.JSONDecodeError, OSError):
            pass
    return {}


def save_state(state):
    _atomic_write_json(STATE_PATH, state)


# Longer explanations shown in the Log (dark orange) by the small "?" buttons
# next to some controls. Add an entry here and a _help_button(...) call to
# give another control its own "?".
def _macos_scheduling_help_blocks():
    interpreter = sys.executable
    real = os.path.realpath(interpreter)
    blocks = [
        ("p", "Scheduled runs on macOS use a launchd background job. It keeps running after this "
              "window is closed."),
        ("h", "When it runs"),
        ("b", "If the Mac is asleep at the scheduled time, the run happens when it wakes."),
        ("b", "If the Mac is switched off or you are logged out, that run is skipped."),
        ("b", "\u201cPause Auto Runs\u201d stops scheduled runs at once; \u201cRun Now\u201d always works."),
        ("b", "\u201cRun background job now (test)\u201d starts the job exactly as launchd will."),
        ("h", "Settings"),
        ("b", "The job uses the SAVED settings. \u201cSave Settings\u201d updates an enabled job "
              "automatically \u2014 no need to disable and enable it again."),
        ("h", "Full Disk Access"),
        ("p", "Needed when a watched folder is in Desktop, Documents or Downloads, in iCloud or other "
              "cloud storage, or on an external or network volume. Without it, those folders are "
              "skipped and reported in the Log and the run summary."),
        ("b", "System Settings \u203a Privacy & Security \u203a Full Disk Access \u203a +"),
        ("b", f"Press \u21e7\u2318G in the file dialog and paste the Python used for scheduled runs: "
              f"{interpreter}"),
    ]
    if real != interpreter:
        blocks.append(("b", f"That path is a link to {real} \u2014 if the first one can't be added, "
                            f"add this one instead."))
    blocks.append(("b", "Switch it on, then click \u201cRun background job now (test)\u201d to check."))
    return blocks


HELP_TEXTS = {
    "excluded_folders": {
        "title": "Excluded folders",
        "blocks": [
            ("p", "Folders listed here are never deleted, and nobody gets an email about them. They are "
                  "still shown to you: in magenta in the Visualization tab (also as their own entry in the "
                  "User list), and in the run summary under \u201cExcluded folders\u201d with size, number "
                  "of files and when they were changed."),
            ("h", "What to enter"),
            ("b", "A folder name, e.g. pol_microscopy@tu-dresden.de \u2014 excludes every folder with that "
                  "name directly inside a PROJECTS folder (on every watched drive). Capitalisation doesn't "
                  "matter. For a folder deeper inside a user folder, use its full path."),
            ("b", "Or a full path, e.g. D:\\PROJECTS\\pol_microscopy@tu-dresden.de or D:\\Calibration "
                  "\u2014 excludes exactly that folder and everything in it, also outside PROJECTS."),
            ("b", "One entry per line."),
            ("h", "Good to know"),
            ("b", "Takes effect with the next run after Save Settings. Remove an entry and the folder is "
                  "handled normally again: its data then gets its first warning, never an immediate deletion."),
        ],
    },
    "preview_emails": {
        "title": "Emails during a Preview (Dry Run)",
        "blocks": [
            ("b", "No emails (default): the preview only fills the Results and Visualization tabs."),
            ("b", "Admin only: the admin gets the run summary with all users' details as a [Data Storage TEST] "
                  "email. No user gets anything \u2014 good for checking what the users would be told."),
            ("b", "Admin and users: every user who would be warned also gets a [Data Storage TEST] email, to test "
                  "delivery. These don't count as real warnings: the real ones still go out later."),
            ("p", "A preview never deletes anything and never changes the warning history."),
        ],
    },
    "admin_summary_mode": {
        "title": "How often the admin gets the run summary",
        "blocks": [
            ("b", "After every run: one email per run, even when nothing happened."),
            ("b", "Only when something happened (default): sent when a user was emailed, data was deleted, "
                  "or there was a problem. Quiet runs send nothing."),
            ("b", "Once a week: one summary on the chosen weekday, with a list of everything that happened "
                  "since the previous one. Problems (a deletion failed, a drive was not reachable, an email "
                  "could not be sent) are still emailed right away. If the PC is off on that day, the summary "
                  "comes with the next run."),
            ("h", "Good to know"),
            ("b", "Every run is still saved in the Logs folder next to the tool, whatever is chosen here."),
            ("b", "Previews with test emails and the initial cleanup always send their summary."),
            ("b", "Tip for many PCs: all real summaries come from the same sender address, so one mail "
                  "rule can sort them into their own folder."),
        ],
    },
    "initial_cleanup": {
        "title": "Initial cleanup",
        "blocks": [
            ("p", "For starting the tool on drives that already hold a lot of old data: deletes everything "
                  "past the retention period in the email-named user folders right away, once \u2014 "
                  "without warning emails or a final notice."),
            ("h", "How it works"),
            ("b", "A preview runs first and shows exactly what would be deleted. Then the button turns into "
                  "a red DELETE button: check the Results and Visualization tabs, then click DELETE and type "
                  "DELETE to confirm \u2014 or click Cancel. Nothing is deleted before that."),
            ("b", "Only email-named user folders inside PROJECTS folders. Other folders, unassigned "
                  "folders and everything outside PROJECTS are not touched."),
            ("b", "Acquisition PC: files older than the deletion age. Processing PC: PROJECT folders past "
                  "their retention period."),
            ("b", "Each affected user gets one email that their data has been deleted. The admin run "
                  "summary is marked \u201cinitial cleanup\u201d."),
            ("b", "Data that is not past its date yet is handled as usual: warnings, then deletion. From "
                  "then on the normal schedule runs \u2014 no need to switch anything back."),
        ],
    },
    "macos_scheduling": {
        "title": "macOS scheduling",
        "blocks": _macos_scheduling_help_blocks,
    },
    "small_files": {
        "title": "Small files",
        "blocks": [
            ("p", "Files smaller than this size (default 50 KB) are left out of everything users and the "
                  "admin read: notification emails, the PROJECTS details and their visualizations, and the "
                  "per-user/per-folder tables of the run summary. This keeps system clutter like "
                  ".DS_Store or Thumbs.db out of view."),
            ("h", "Good to know"),
            ("b", "They are still deleted on the normal schedule \u2014 just silently."),
            ("b", "Acquisition PC: if a user only has small files due, they get no email at all. "
                  "Processing PC: emails are about whole PROJECT folders, so they always go out."),
            ("b", "Failed deletions are always reported, whatever the size."),
            ("b", "The totals in the run summary tiles and the Visualization tab still include every file "
                  "(the tiles say how many of them are small)."),
            ("b", "Untick the box to include every file, however small."),
        ],
    },
    "min_notice": {
        "title": "Minimum time between first warning and deletion",
        "blocks": [
            ("p", "Nothing is ever deleted sooner than this many days (default 14) after the FIRST warning "
                  "email about it — however often the tool runs."),
            ("h", "When it matters"),
            ("b", "Data that is warned on time (21 days before) is not affected at all."),
            ("b", "Data found late — already past its deletion date, or only a few days before it (e.g. when "
                  "the tool is first switched on, or after shortening the retention) — gets its deletion "
                  "date moved to today + this many days. The first email already quotes that date."),
            ("b", "The remaining warnings (e.g. 7, 3, 1 days) then count down to that date; the skipped "
                  "earlier ones (21, 14) are not sent afterwards."),
            ("h", "Good to know"),
            ("b", "Protects users when runs are frequent (e.g. every 5 minutes) and when emails are queued "
                  "instead of sent."),
            ("b", "If a warning email fails, nothing counts as warned and the period starts with the next "
                  "email that does go out."),
            ("b", "Untick the box to switch it off (old behavior): data found already overdue gets a "
                  "one-time final notice and is deleted on the next run."),
        ],
    },
    "pc_mode": {
        "title": "Acquisition PC / Processing PC",
        "blocks": [
            ("h", "Acquisition PC"),
            ("b", "Every file is tracked on its own and deleted once it is older than the deletion age "
                  "(default 42 days = 6 weeks)."),
            ("b", "Warnings 21, 14, 7, 3 and 1 day(s) before deletion (Scheduling tab)."),
            ("h", "Processing PC"),
            ("p", "Expected layout: PROJECTS / user@tu-dresden.de / PROJECT1, PROJECT2, ... Each PROJECT<number> "
                  "folder (PROJECT0 ... PROJECT99 and beyond, gaps are fine) is handled as ONE unit. A name may "
                  "follow after an underscore, e.g. PROJECT1_Test1 or PROJECT4_Zebrafish."),
            ("b", "It is kept for at least the retention period after it was created (default 90 days) AND for "
                  "the “kept after last change” period (default 42 days) after the last change to any "
                  "file or subfolder inside it. When both have passed, the whole folder is deleted."),
            ("b", "Any change inside the folder moves its deletion date back and restarts its warnings."),
            ("b", "Emails to users and the admin show every PROJECT folder with its age, creation date, last "
                  "change and deletion date — including folders older than the retention period that "
                  "are only kept because they changed recently."),
            ("b", "A folder deleted and later created again under the same name counts as a new folder."),
            ("b", "Anything else in the user folder (differently named folders, loose files) and non-email "
                  "folders directly in PROJECTS are reported as file issues to the user and admin. "
                  "They are never deleted. Users are reminded at most once a week."),
            ("h", "Good to know"),
            ("b", "The folder’s creation date comes from Windows/macOS. On Linux the date the tool first "
                  "saw the folder is used instead (shown as “first seen”)."),
            ("b", "Switching the mode offers to apply that mode’s default settings."),
        ],
    },
    "projects": {
        "title": "PROJECTS auto-detection",
        "blocks": [
            ("p", "Every scan searches the General folders above for any folder named \u201cPROJECTS\u201d "
                  "(at any depth, any capitalization) — there is no separate list to maintain."),
            ("h", "Each subfolder directly inside a PROJECTS folder is tracked on its own"),
            ("b", "Named like an email address (e.g. anna.muster@tu-dresden.de): that person gets their "
                  "own notification emails and appears in the PROJECTS details of the admin email."),
            ("b", "Any other name (\u201cunassigned\u201d): reported to the admin only — or left completely "
                  "untouched if \u201cIgnore non-email subfolders\u201d is ticked. Acquisition PC: its old "
                  "files are deleted on the normal schedule. Processing PC: listed as a file issue, never "
                  "deleted."),
            ("b", "Files lying loose directly in PROJECTS (not in any subfolder) are treated the same way, "
                  "listed as \u201cPROJECTS (loose files)\u201d (Processing PC: \u201cPROJECTS (file "
                  "issues)\u201d)."),
            ("b", "Processing PC only: inside each user folder, every PROJECT<number> folder is handled as "
                  "one unit (see the \u201c?\u201d next to Mode)."),
            ("h", "Good to know"),
            ("b", "Files outside PROJECTS folders are never deleted unless \u201cAlso delete old files "
                  "OUTSIDE PROJECTS folders\u201d is enabled."),
            ("b", "The same email folder under several PROJECTS folders counts as one person — one set "
                  "of emails."),
            ("b", "A watched folder that is itself named PROJECTS is treated as a PROJECTS folder."),
        ],
    },
    # Each entry: title + blocks. Block kinds: "p" paragraph, "h" small
    # heading, "b" bullet point. Rendered by CleanupApp.show_help().
    "test_owner_emails": {
        "title": "Test All Owner Emails",
        "blocks": [
            ("p", "Sends every PROJECTS user (each subfolder named like an email address) one real "
                  "test email right away, subject tagged [Data Storage TEST]."),
            ("p", "It looks exactly like a real notification — greeting, text and the colored "
                  "visualization of their current data — so you can check the addresses and see "
                  "what users will receive."),
            ("h", "Safe to use"),
            ("b", "No files are deleted or changed."),
            ("b", "The notification history is not touched — real warnings still go out as scheduled."),
            ("b", "Unassigned (non-email) PROJECTS folders and the General folders get nothing."),
            ("h", "Good to know"),
            ("b", "With \u201cReport PROJECTS users to the admin\u201d on, the admin "
                  "gets one overview of who was tested and whether each send worked."),
            ("b", "Sent immediately, even if \u201cQueue emails instead of sending\u201d is on."),
            ("b", "Uses the settings currently on screen, even if they are not saved yet."),
        ],
    },
    "scan_drives_parallel": {
        "title": "Scan different drives at the same time",
        "blocks": [
            ("p", "When your watched folders (including the PROJECTS user folders inside them) are spread "
                  "over several drives or network shares, each drive is scanned by its own helper at the "
                  "same time. A run then takes about as long as the slowest drive instead of all drives "
                  "added up."),
            ("h", "How it decides"),
            ("b", "Folders on the SAME drive are still scanned one after another — two scans on one disk "
                  "would only make it jump back and forth."),
            ("b", "Each drive uses the \u201cParallel scan workers\u201d number on its own, so two drives "
                  "with 8 workers means up to 16 requests at once."),
            ("h", "Good to know"),
            ("b", "Only the scanning overlaps. Notifications, deletions and the saved history are still "
                  "handled one folder group after another, in the usual order."),
            ("b", "With a single drive it makes no difference. The Log shows how many drives were "
                  "scanned and how long it took."),
        ],
    },
    "scan_workers": {
        "title": "Parallel scan workers",
        "blocks": [
            ("p", "How many files are checked at the same time during a scan. For every file the tool "
                  "asks the file system for its size and last-modified date; this setting runs several "
                  "of those requests in parallel."),
            ("p", "It only changes how fast a scan is — never which files are found, warned or deleted."),
            ("h", "Recommended values"),
            ("b", "1 — one file after another (the original, fully sequential behavior)."),
            ("b", "1–4 — local disk or SSD; more workers bring little."),
            ("b", "8–16 — network shares (SMB/NFS, NAS, file server): each request mostly waits on the "
                  "network, not your CPU, so running many at once hides that waiting time."),
            ("h", "Good to know"),
            ("b", "Very high values can put noticeable load on a shared file server — increase step by "
                  "step and compare scan times in the Log."),
            ("b", "Several folders on one drive (e.g. the PROJECTS user folders): the workers are shared "
                  "out over them, so up to that many folders are scanned at the same time — each folder "
                  "listing overlaps too, which helps most on network shares."),
            ("b", "A single big folder: the workers check its files in parallel instead."),
        ],
    },
}


def summarize_warning_history(folders, state=None):
    """
    Counts, for files inside `folders`, the latest notification stage on
    record in the saved history: {offset_days: n, ...} where 0 = final
    notice. Each file counts once, at its most advanced stage (smallest
    offset). Files with no history at all aren't counted.
    """
    state = load_state() if state is None else state
    roots = [Path(f).resolve() for f in folders]
    counts = {}
    for key, rec in state.items():
        warned = (rec or {}).get("warned") or []
        if not warned:
            continue
        kp = Path(key)
        if any(r == kp or r in kp.parents for r in roots):
            stage = min(int(w) for w in warned)
            counts[stage] = counts.get(stage, 0) + 1
    return counts


def reset_warning_history(cfg, entity_names=None):
    """
    Forgets the saved notification ("warning") history, so the next run
    treats the affected files (Processing PC: PROJECT folders) as if no
    notification had ever been sent: data inside the warning window gets its
    warning again, and data already past its deletion date is warned first
    and deleted no sooner than the minimum time between first warning and
    deletion (or, with that switched off, after a final notice one run later)
    — never immediately. The reset itself deletes no files.

    entity_names: None = everything; otherwise a list of entity names as
    returned by discover_entities (e.g. "General", an owner's email address,
    "PROJECTS/misc (unassigned)") — only history for files inside those
    entities' folders is removed.

    A timestamped backup of the history file is written next to it first.
    Returns (removed_entries, backup_path_or_None).
    """
    state = load_state()
    if not state:
        return 0, None

    if entity_names is None:
        keep = {}
    else:
        wanted = set(entity_names)
        scopes = []
        for entity in discover_entities(cfg):
            if entity["name"] not in wanted:
                continue
            roots = [Path(f).resolve() for f in entity["folders"]]
            excl = [Path(e).resolve() for e in (entity.get("exclude") or [])]
            scopes.append((roots, excl))

        def in_scope(key):
            kp = Path(key)
            for roots, excl in scopes:
                if any(r == kp or r in kp.parents for r in roots) and not any(
                    e == kp or e in kp.parents for e in excl
                ):
                    return True
            return False

        keep = {k: v for k, v in state.items() if not in_scope(k)}

    removed = len(state) - len(keep)
    if removed == 0:
        return 0, None

    stamp = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
    backup_path = STATE_PATH.with_name(f"{STATE_PATH.stem}_backup_{stamp}.json")
    try:
        _atomic_write_json(backup_path, state)
    except OSError:
        backup_path = None
    save_state(keep)
    return removed, backup_path


def load_schedule_state():
    if SCHEDULE_STATE_PATH.exists():
        try:
            with open(SCHEDULE_STATE_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except (json.JSONDecodeError, OSError):
            pass
    return {}


def save_schedule_state(state):
    _atomic_write_json(SCHEDULE_STATE_PATH, state)


# --------------------------------------------------------------------------
# Windows "run at login" registration
# --------------------------------------------------------------------------

def set_startup_enabled(enabled):
    if winreg is None:
        raise RuntimeError("Run-at-startup is only implemented for Windows.")
    key = winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_PATH, 0, winreg.KEY_SET_VALUE)
    try:
        if enabled:
            script_path = str(Path(__file__).resolve())
            pythonw = Path(sys.executable).with_name("pythonw.exe")
            interpreter = str(pythonw) if pythonw.exists() else sys.executable
            command = f'"{interpreter}" "{script_path}" --background'
            winreg.SetValueEx(key, STARTUP_VALUE_NAME, 0, winreg.REG_SZ, command)
        else:
            try:
                winreg.DeleteValue(key, STARTUP_VALUE_NAME)
            except FileNotFoundError:
                pass
    finally:
        winreg.CloseKey(key)


BACKGROUND_LOCK_PATH = Path.home() / ".file_cleanup_background.lock"


def start_background_service_now():
    """
    Starts the Windows background service immediately (detached, no
    window), so enabling "run at login" takes effect right away instead of
    only at the next login. Harmless if one is already running: a second
    instance notices the first and exits on its own.
    """
    if sys.platform != "win32":
        raise RuntimeError("The background service is only used on Windows.")
    script_path = str(Path(__file__).resolve())
    pythonw = Path(sys.executable).with_name("pythonw.exe")
    interpreter = str(pythonw) if pythonw.exists() else sys.executable
    flags = (getattr(subprocess, "DETACHED_PROCESS", 0x8)
             | getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0x200)
             | getattr(subprocess, "CREATE_NO_WINDOW", 0x08000000))
    subprocess.Popen([interpreter, script_path, "--background"], creationflags=flags, close_fds=True,
                     stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def is_background_service_running():
    try:
        return _pid_alive(int(BACKGROUND_LOCK_PATH.read_text().split()[0]))
    except (OSError, ValueError, IndexError):
        return False


def is_startup_enabled():
    if winreg is None:
        return False
    try:
        key = winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_PATH, 0, winreg.KEY_READ)
    except OSError:
        return False
    try:
        winreg.QueryValueEx(key, STARTUP_VALUE_NAME)
        return True
    except FileNotFoundError:
        return False
    finally:
        winreg.CloseKey(key)


# --------------------------------------------------------------------------
# Linux "systemd --user timer" registration
# --------------------------------------------------------------------------

def _systemd_paths():
    return SYSTEMD_UNIT_DIR / SYSTEMD_SERVICE_NAME, SYSTEMD_UNIT_DIR / SYSTEMD_TIMER_NAME


def is_systemd_timer_enabled():
    if not sys.platform.startswith("linux"):
        return False
    try:
        result = subprocess.run(
            ["systemctl", "--user", "is-enabled", SYSTEMD_TIMER_NAME],
            capture_output=True, text=True, timeout=5,
        )
        return result.returncode == 0 and "enabled" in result.stdout
    except (OSError, subprocess.SubprocessError):
        return False


def set_systemd_timer_enabled(enabled, hour, minute, interval_minutes=None):
    if not sys.platform.startswith("linux"):
        raise RuntimeError("systemd scheduling is only implemented for Linux.")
    service_path, timer_path = _systemd_paths()
    if enabled:
        SYSTEMD_UNIT_DIR.mkdir(parents=True, exist_ok=True)
        script_path = Path(__file__).resolve()
        interpreter = sys.executable

        service_path.write_text(
            "[Unit]\n"
            "Description=File Cleanup scheduled scan\n\n"
            "[Service]\n"
            "Type=oneshot\n"
            "Environment=PYTHONUNBUFFERED=1\n"
            f"StandardOutput=append:{SYSTEMD_LOG_PATH}\n"
            f"StandardError=append:{SYSTEMD_LOG_PATH}\n"
            f'ExecStart="{interpreter}" "{script_path}" --run\n'
        )
        timer_path.write_text(
            "[Unit]\n"
            "Description=Run File Cleanup on schedule\n\n"
            "[Timer]\n"
            + (
                f"OnActiveSec={int(interval_minutes)}min\n"
                f"OnUnitActiveSec={int(interval_minutes)}min\n\n"
                if interval_minutes else
                f"OnCalendar=*-*-* {hour:02d}:{minute:02d}:00\n"
                "Persistent=true\n\n"
            ) +
            "[Install]\n"
            "WantedBy=timers.target\n"
        )
        subprocess.run(["systemctl", "--user", "daemon-reload"], check=True, timeout=10)
        subprocess.run(["systemctl", "--user", "enable", "--now", SYSTEMD_TIMER_NAME], check=True, timeout=10)
    else:
        subprocess.run(["systemctl", "--user", "disable", "--now", SYSTEMD_TIMER_NAME], check=False, timeout=10)


# --------------------------------------------------------------------------
# macOS "launchd" registration
# --------------------------------------------------------------------------

LAUNCHD_LABEL = "local.file-cleanup-tool"
LAUNCHD_PLIST_PATH = Path.home() / "Library" / "LaunchAgents" / f"{LAUNCHD_LABEL}.plist"
LAUNCHD_LOG_PATH = Path.home() / ".file_cleanup_launchd.log"


def trigger_launchd_job_now():
    """Asks launchd to start the job immediately — the exact same way it runs
    at the scheduled time (same interpreter, environment and permissions),
    so it's the most realistic test of the background setup."""
    if sys.platform != "darwin":
        raise RuntimeError("launchd scheduling is only implemented for macOS.")
    subprocess.run(["launchctl", "start", LAUNCHD_LABEL], check=True, capture_output=True, timeout=10)


def is_launchd_job_enabled():
    if sys.platform != "darwin":
        return False
    try:
        result = subprocess.run(["launchctl", "list"], capture_output=True, text=True, timeout=5)
        return LAUNCHD_LABEL in result.stdout
    except (OSError, subprocess.SubprocessError):
        return False


def set_launchd_job_enabled(enabled, hour, minute, interval_minutes=None):
    if sys.platform != "darwin":
        raise RuntimeError("launchd scheduling is only implemented for macOS.")

    if enabled:
        LAUNCHD_PLIST_PATH.parent.mkdir(parents=True, exist_ok=True)
        from xml.sax.saxutils import escape as _xml_escape
        script_path = _xml_escape(str(Path(__file__).resolve()))
        interpreter = _xml_escape(sys.executable)
        log_path = _xml_escape(str(LAUNCHD_LOG_PATH))
        plist_content = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" '
            '"http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n'
            '<plist version="1.0">\n'
            "<dict>\n"
            "    <key>Label</key>\n"
            f"    <string>{LAUNCHD_LABEL}</string>\n"
            "    <key>ProgramArguments</key>\n"
            "    <array>\n"
            f"        <string>{interpreter}</string>\n"
            f"        <string>{script_path}</string>\n"
            "        <string>--run</string>\n"
            "    </array>\n"
            + (
                "    <key>StartInterval</key>\n"
                f"    <integer>{int(interval_minutes) * 60}</integer>\n"
                if interval_minutes else
                "    <key>StartCalendarInterval</key>\n"
                "    <dict>\n"
                "        <key>Hour</key>\n"
                f"        <integer>{hour}</integer>\n"
                "        <key>Minute</key>\n"
                f"        <integer>{minute}</integer>\n"
                "    </dict>\n"
            ) +
            "    <key>StandardOutPath</key>\n"
            f"    <string>{log_path}</string>\n"
            "    <key>StandardErrorPath</key>\n"
            f"    <string>{log_path}</string>\n"
            "    <key>EnvironmentVariables</key>\n"
            "    <dict>\n"
            "        <key>PYTHONUNBUFFERED</key>\n"
            "        <string>1</string>\n"
            "    </dict>\n"
            "    <key>RunAtLoad</key>\n"
            "    <false/>\n"
            "</dict>\n"
            "</plist>\n"
        )
        LAUNCHD_PLIST_PATH.write_text(plist_content)
        # Unload any previous version first (ignore failure — fine if nothing was loaded yet)
        subprocess.run(["launchctl", "unload", str(LAUNCHD_PLIST_PATH)], capture_output=True, timeout=10)
        subprocess.run(["launchctl", "load", "-w", str(LAUNCHD_PLIST_PATH)], check=True, timeout=10)
    else:
        subprocess.run(
            ["launchctl", "unload", "-w", str(LAUNCHD_PLIST_PATH)], capture_output=True, timeout=10
        )


# --------------------------------------------------------------------------
# Entity discovery (General folders + PROJECTS auto-discovery)
# --------------------------------------------------------------------------

def _find_projects_dirs(root):
    """
    Walks the whole subtree under `root` looking for any directory named
    "PROJECTS" (case-insensitive), at any depth — not just an immediate
    child, since a real layout can easily bury it a few folders down (e.g.
    General/SomeUser/Image_Analysis/PROJECTS/owner@example.com/...).
    Directory-listing only, no file stats, so it's cheap relative to the
    file scan that follows. Never descends further into a PROJECTS folder
    once found — its own subfolders are handled separately as owner/
    unassigned entities, not searched again for a nested PROJECTS inside.
    """
    if Path(root).name.strip().upper() == "PROJECTS":
        return [Path(root)]  # the watched folder itself is a PROJECTS folder
    found = []
    try:
        for dirpath, dirnames, _filenames in os.walk(root):
            keep = []
            for name in dirnames:
                if name.lower() in SYSTEM_FOLDER_NAMES:
                    continue  # never search the recycle bin etc.
                if name.strip().upper() == "PROJECTS":
                    found.append(Path(dirpath) / name)
                else:
                    keep.append(name)
            dirnames[:] = keep  # prune: don't descend into a detected PROJECTS folder here
    except OSError:
        pass
    return found


def _exclusion_matcher(cfg):
    """Returns (is_excluded(path) -> bool, full_paths) for the "Excluded
    folders" list. An entry with a path separator is a full path (that folder
    and everything in it); any other entry is a folder name, matched anywhere
    inside a PROJECTS folder (e.g. pol_microscopy@tu-dresden.de). Both are
    case-insensitive."""
    names, paths = set(), []
    raw_list = cfg.get("excluded_folders", []) or []
    if isinstance(raw_list, str):  # hand-edited settings file
        raw_list = raw_list.splitlines()
    for raw in raw_list:
        e = str(raw).strip().strip('"').rstrip("/\\")
        if not e:
            continue
        if "/" in e or "\\" in e or (len(e) == 2 and e[1] == ":"):
            paths.append(os.path.normcase(os.path.normpath(e)))
        else:
            names.add(e.lower())

    def is_path_excluded(path):
        if not paths:
            return False
        n = os.path.normcase(os.path.normpath(str(path)))
        return any(n == x or n.startswith(x.rstrip("/\\") + os.sep) for x in paths)

    def is_excluded(path):
        return Path(path).name.lower() in names or is_path_excluded(path)
    is_excluded.by_path = is_path_excluded
    return is_excluded, [Path(x) for x in paths]


def _dedupe_nested(paths):
    """Keeps each folder once, and drops any folder that lies inside another
    one of the list (D:\\PROJECTS when D:\\ is watched too): it would be
    scanned twice and everything in it counted twice."""
    out, seen = [], []
    for p in paths:
        n = os.path.normcase(os.path.normpath(str(p)))
        if n in seen or any(n.startswith(x.rstrip("/\\") + os.sep) for x in seen):
            continue
        out.append(p)
        seen.append(n)
    # a folder listed before one of its parents: drop it now that the parent is known
    return [p for p in out if not any(
        os.path.normcase(os.path.normpath(str(p))).startswith(os.path.normcase(os.path.normpath(str(q))).rstrip("/\\") + os.sep)
        for q in out if q is not p)]


def dropped_watched_folders(cfg):
    """Watched folders that discover_entities ignores because they are listed
    twice or lie inside another watched folder (for the run log)."""
    raw = [Path(f) for f in cfg.get("folders", []) if str(f).strip()]
    kept = {os.path.normcase(os.path.normpath(str(p))) for p in _dedupe_nested(raw)}
    out, seen = [], set()
    for p in raw:
        n = os.path.normcase(os.path.normpath(str(p)))
        if n not in kept or n in seen:
            out.append(str(p))
        seen.add(n)
    return out


def discover_entities(cfg):
    """
    Returns a list of {"name", "email" (or None), "folders": [Path,...]}.
    The first entity, if any general folders are configured, is always
    "General" and carries an extra "exclude" key: the auto-detected
    PROJECTS folders below, so scan_folder_set can skip them there (they're
    scanned individually instead, one entity per owner) rather than being
    counted twice.

    PROJECTS auto-detection: any folder named "PROJECTS" (case-insensitive)
    anywhere under a General folder — at any depth, not just directly
    inside it, and independently under every General folder you've
    configured (so two PROJECTS folders on two different drives are each
    found and handled the same way) — is treated as a projects root; no
    separate configuration needed. Its own immediate subfolders are then
    handled exactly as before: one named like an email address becomes
    its own tracked "owner" entity (own warning history, own emails);
    anything else becomes an "unassigned" entity reported to the admin
    address, unless ignore_unassigned_projects_folders is on, in which
    case it's skipped entirely (left fully untouched).

    If the same owner email turns up under more than one detected PROJECTS
    folder (e.g. mirrored across two drives), those folders are merged
    into that owner's single entity rather than creating a duplicate —
    they get one combined notification covering every folder found for
    them, not a separate email per folder. Matched case-insensitively;
    the address as first encountered is what's used for display and as
    the actual recipient.
    """
    entities = []
    general_folders = _dedupe_nested([Path(f) for f in cfg.get("folders", []) if str(f).strip()])
    ignore_unassigned = cfg.get("ignore_unassigned_projects_folders", False)
    # Processing PC: owner folders are handled per PROJECT<number> subfolder,
    # and anything at the PROJECTS level that isn't an email folder is only
    # reported as a file issue (never deleted).
    processing = pc_mode(cfg) == "processing"

    # "Excluded folders": never deleted or emailed, only shown to the admin
    is_excluded, excluded_paths = _exclusion_matcher(cfg)

    detected_projects_dirs = []
    owner_by_email = {}
    unassigned_entities = []
    excluded_by_key = {}  # shown to the admin (magenta), never deleted or emailed

    def _add_excluded(p, key=None):
        # by name: "pol_microscopy@tu-dresden.de"; by full path: "<parent>/<folder>" for context
        label = p.name if key else f"{p.parent.name}/{p.name}"
        key = key or os.path.normcase(os.path.normpath(str(p)))
        if key in excluded_by_key:
            if p not in excluded_by_key[key]["folders"]:
                excluded_by_key[key]["folders"].append(p)
        else:
            excluded_by_key[key] = {"name": f"{label} (excluded)", "email": None, "excluded": True,
                                    "folders": [p]}
    for root in general_folders:
        if not root.exists():
            continue
        for child in _find_projects_dirs(root):
            if is_excluded.by_path(child) or child in detected_projects_dirs:
                continue  # inside an "Excluded folder" (shown as that), or already found
            detected_projects_dirs.append(child)
            try:
                entries = list(child.iterdir())
            except OSError:
                entries = []
            all_subs = sorted(p for p in entries if p.is_dir())
            for p in all_subs:
                if is_excluded(p):
                    _add_excluded(p, key="name:" + p.name.lower())
            entries = [p for p in entries if not is_excluded(p)]
            subs = [p for p in all_subs if not is_excluded(p)]
            # Files lying loose directly in PROJECTS (not in any subfolder) are
            # handled like an unassigned subfolder: reported to the admin and
            # cleaned on the same schedule — or left alone with ignore_unassigned.
            if processing:
                if not ignore_unassigned:
                    issues = []
                    for p in entries:
                        try:
                            is_dir = p.is_dir()
                        except OSError:
                            continue
                        if is_dir and EMAIL_RE.match(p.name):
                            continue
                        if not is_dir and p.name.lower() in NAMING_IGNORED_FILES:
                            continue
                        issues.append(p)
                    if issues:
                        unassigned_entities.append({
                            "name": f"{child.name} (file issues)",
                            "email": None,
                            "unassigned": True,
                            "naming_only": True,
                            "folders": [child],
                            "naming_paths": issues,
                        })
                for sub in subs:
                    if EMAIL_RE.match(sub.name):
                        key = sub.name.lower()
                        if key in owner_by_email:
                            owner_by_email[key]["folders"].append(sub)
                        else:
                            owner_by_email[key] = {"name": sub.name, "email": sub.name, "folders": [sub],
                                                   "project_mode": True}
                continue
            if not ignore_unassigned and any(p.is_file() for p in entries):
                unassigned_entities.append({
                    "name": f"{child.name} (loose files)",
                    "email": None,
                    "unassigned": True,
                    "folders": [child],
                    "exclude": all_subs,  # only the top level: every subfolder is its own entity
                })
            for sub in subs:
                if EMAIL_RE.match(sub.name):
                    key = sub.name.lower()
                    if key in owner_by_email:
                        owner_by_email[key]["folders"].append(sub)
                    else:
                        owner_by_email[key] = {"name": sub.name, "email": sub.name, "folders": [sub]}
                    inner = [x for x in excluded_paths if sub in x.parents]
                    if inner:
                        owner_by_email[key].setdefault("exclude", []).extend(inner)
                elif not ignore_unassigned:
                    unassigned_entities.append({
                        "name": f"{child.name}/{sub.name} (unassigned)",
                        "email": None,
                        "unassigned": True,
                        "folders": [sub],
                    })
                # else: ignore_unassigned is on -> skip entirely, left completely untouched

    if general_folders:
        entities.append({
            "name": "General", "email": None, "folders": general_folders, "general": True,
            "exclude": detected_projects_dirs + [p for p in excluded_paths
                                                 if not any(p == d or d in p.parents
                                                            for d in detected_projects_dirs)],
        })
    entities.extend(owner_by_email.values())
    entities.extend(unassigned_entities)
    # full-path entries (anywhere, also deeper inside a user folder) that exist
    listed = {os.path.normcase(os.path.normpath(str(f))) for e in excluded_by_key.values() for f in e["folders"]}
    for x in excluded_paths:
        if x.is_dir() and os.path.normcase(os.path.normpath(str(x))) not in listed:
            _add_excluded(x)
    entities.extend(excluded_by_key.values())

    return entities


# --------------------------------------------------------------------------
# Core scanning / cleanup logic
# --------------------------------------------------------------------------

REAL_SUBJECT_TAG = "PoL Data Storage"
# Test emails: "[Data Storage TEST]" / "[Data Storage TEST - My System]"
TEST_SUBJECT_TAG = "Data Storage TEST"
# Display name shown as the sender in recipients' mail clients
MAIL_FROM_NAME = "PoL Microscopy Data Management"

HELP_GUIDE_FILENAME = "PoL_CleanUp_Help.html"  # ships with the tool, in the same folder
ABOUT_CREDIT = (
    "Conceived, tested and refined by Johannes Girstmair at PoL Microscopy, TU Dresden \u2014 "
    "written with Claude.ai (Anthropic)."
)

# Little broom for the About tab: one entry per line, each a list of
# (column, text, color-tag) pieces placed on a fixed-width grid.
_BROOM_WIDTH = 32
_BROOM_ART = [
    [(4, "+", "spark"), (15, "||", "handle"), (26, "*", "spark")],
    [(9, ".", "spark"), (15, "||", "handle"), (21, ".", "spark")],
    [(15, "||", "handle")],
    [(1, "*", "spark"), (15, "||", "handle"), (29, "+", "spark")],
    [(15, "||", "handle")],
    [(11, ".---", "band"), (15, "||", "handle"), (17, "---.", "band")],
    [(11, "|  ", "band"), (14, "^  ^", "face"), (18, "  |", "band")],
    [(11, "|  ", "band"), (14, "\\__/", "face"), (18, "  |", "band")],
    [(11, "'--------'", "band")],
    [(10, "/||||||||||\\", "bristle")],
    [(9, "/||||||||||||\\", "bristle")],
    [(8, "/||||||||||||||\\", "bristle")],
    [(8, "\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"", "bristle")],
    [(3, "o", "dust"), (7, ".", "dust"), (25, ".", "dust"), (28, "o", "dust")],
    [(5, ".", "dust"), (10, "o", "dust"), (21, "o", "dust"), (26, ".", "dust")],
]
_BROOM_COLORS = {
    "handle": "#9c6b3c", "band": "#c0504d", "face": "#6b2020",
    "bristle": "#e0b04a", "spark": "#f0a63a", "dust": "#9aa0a6",
}  # subject prefix of all real (non-test) emails


def _subject_tag(base, system_name):
    """Subject prefix. Real emails ('[Cleanup]'): 'PoL Data Storage:' or
    'PoL Data Storage - My System:'. Test emails ('[Cleanup TEST]') keep the
    bracket style: '[Data Storage TEST]' / '[Data Storage TEST - My System]'."""
    if base == "[Cleanup]":
        return f"{REAL_SUBJECT_TAG} - {system_name}:" if system_name else f"{REAL_SUBJECT_TAG}:"
    if base == "[Cleanup TEST]":
        base = f"[{TEST_SUBJECT_TAG}]"
    if not system_name:
        return base
    return f"{base[:-1]} - {system_name}]"


def _user_greeting(system_name):
    """Opening line for emails addressed to PROJECTS folder owners."""
    return f"Dear {system_name} user," if system_name else "Dear user,"


ADMIN_GREETING = "Dear CleanUp admin,"


def _bytes_fmt(n):
    n = float(n)
    for unit in ["B", "KB", "MB", "GB", "TB"]:
        if abs(n) < 1024:
            return f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} PB"


_MONTH_ABBR = ["Jan", "Feb", "Mar", "Apr", "May", "Jun",
               "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]


def _deletion_date(days_until):
    """
    Earliest calendar date a file with `days_until` days left can be deleted,
    formatted like '1 Oct 2026'. Files already overdue (days_until <= 0) are
    held until the next scheduled (daily) run, so they map to tomorrow.
    Month names are hard-coded in English so the output doesn't depend on the
    machine's locale (a German Windows would otherwise print 'Okt').
    """
    d = datetime.now().date() + timedelta(days=max(days_until, 1))
    return f"{d.day} {_MONTH_ABBR[d.month - 1]} {d.year}"


def _days_left_text(day):
    """'today' / 'tomorrow' / 'in 12 days' for a deletion date."""
    if isinstance(day, datetime):
        day = day.date()
    n = (day - datetime.now().date()).days
    return "today" if n <= 0 else "tomorrow" if n == 1 else f"in {n} days"


def _fmt_entry_sized(path, mtime, size, days_until):
    when = "overdue" if days_until <= 0 else f"on {_deletion_date(days_until)}"
    return f"{path}  ({_bytes_fmt(size)}, last modified {mtime:%Y-%m-%d}, deletion {when})"


class _FolderNode:
    """
    One node in a folder-size tree: aggregate size/count for everything at
    or below this folder, plus its direct subfolder nodes. `overdue_size` and
    `warning_size` are used only by the status tree behind the Visualization
    tab (see scan_folder_set) — every other tree in this file just leaves
    them at 0, which is harmless since nothing reads them there.
    """
    __slots__ = ("size", "count", "overdue_size", "warning_size", "children", "excluded")

    def __init__(self):
        self.size = 0
        self.count = 0
        self.overdue_size = 0
        self.warning_size = 0
        self.children = {}
        self.excluded = False  # an "Excluded folder": shown in magenta, never deleted


EXCLUDED_COLOR = "#d03ad0"  # magenta: excluded folders (admin views only)


def _mark_excluded(node):
    node.excluded = True
    for child in node.children.values():
        _mark_excluded(child)


def _tree_remove_deleted(trees, folders, path, size):
    """Takes one just-deleted (overdue) file back out of the per-folder trees,
    so visualizations show the folder as it is AFTER the run. Folders left
    with no files are dropped from the tree."""
    p = Path(path)
    for folder in folders:
        try:
            parts = p.relative_to(folder).parts[:-1]
        except ValueError:
            continue
        node = trees.get(folder)
        if node is None:
            return
        chain = [node]
        for part in parts:
            node = node.children.get(part)
            if node is None:
                break
            chain.append(node)
        for n in chain:
            n.size = max(0, n.size - size)
            n.count = max(0, n.count - 1)
            n.overdue_size = max(0, n.overdue_size - size)
        for parent, name in zip(chain, parts):
            child = parent.children.get(name)
            if child is not None and child.count == 0:
                del parent.children[name]
                break
        return


def _tree_add(root_node, rel_parts, size, count=1, overdue=0, warning=0):
    """
    Walks/creates rel_parts (a folder path's components, no filename) under
    root_node, adding size/count (and, for the status tree, overdue/warning
    bytes) to root_node itself and every folder along the way, so every
    node's totals already include everything below it. Pure dict/attribute
    bookkeeping on data already in hand — no extra I/O, so this is free to
    do for every file already being stat()'d anyway. Returns the deepest
    node reached (root_node itself if rel_parts is empty).
    """
    node = root_node
    node.size += size
    node.count += count
    node.overdue_size += overdue
    node.warning_size += warning
    for part in rel_parts:
        node = node.children.setdefault(part, _FolderNode())
        node.size += size
        node.count += count
        node.overdue_size += overdue
        node.warning_size += warning
    return node


def _path_html(text):
    """
    HTML-escapes a folder/file path for use in an email body and makes it
    email-friendly:
      - a <wbr> after every "/" lets long paths wrap at folder boundaries,
        and each folder name is kept in one piece (no break at hyphens
        etc.); <wbr> adds no character, so copying still gives the path;
      - mail programs (Apple Mail, Outlook, Gmail) turn anything that looks
        like an email address or a web domain into a link — e.g. the
        "tu-dresden.de" of an email-named PROJECTS folder, or a file name
        like "notes.md". Two layers stop that: an invisible zero-width
        non-joiner after every "@" and before every "." breaks up the
        pattern the detectors look for, and the whole path sits inside an
        <a> element without href (a plain, unclickable anchor) — mail
        programs don't add their own links inside an existing anchor.
        Note the zero-width characters ARE (invisible) characters when the
        path is copied out of the HTML email — the plain-text version of
        each email keeps the paths untouched for copy/paste.
    """
    def seg(x):
        x = (x.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
             .replace("@", "@&zwnj;").replace(".", "&zwnj;."))
        # nowrap keeps each folder name in one piece (browsers would
        # otherwise also break at hyphens, e.g. "tu-|dresden.de")
        return f'<span style="white-space:nowrap;">{x}</span>' if x else ""

    parts = re.split(r"([/\\])", str(text))
    inner = "".join(f"{p}<wbr>" if p in ("/", "\\") else seg(p) for p in parts)
    return ('<a style="color:inherit; text-decoration:none; cursor:text; pointer-events:none;">'
            + inner + "</a>")


# Wrap at <wbr> points (after "/") first; only break inside a name if a
# single folder name is longer than the whole line.
_PATH_WRAP_CSS = "word-break:normal; overflow-wrap:break-word;"

_PATH_TOKEN_RE = re.compile(r"\S*[/\\]\S*")


def _text_with_paths_html(text):
    """HTML-escapes free text, giving any path-like token (anything
    containing a slash) the _path_html treatment."""
    parts = re.split(f"({_PATH_TOKEN_RE.pattern})", str(text))
    esc = lambda x: x.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")  # noqa: E731
    return "".join(_path_html(p) if i % 2 else esc(p) for i, p in enumerate(parts))


def _viz_size_split(size, overdue, warning, global_max):
    """
    Returns (used_frac, safe_frac, warning_frac, overdue_frac), each a
    fraction of a full-width bar (0..1): used_frac is how much of the bar
    this folder's size earns on a log scale relative to global_max (so a
    100 GB folder stays visible next to a 78 TB one, instead of vanishing
    on a linear scale); the other three say what portion of THAT used
    width is safe/warning/overdue, in proportion to the folder's own bytes
    in each category (they always sum back to used_frac). Shared by the
    live Tkinter Visualization tab and the exported HTML version so both
    always agree on what "size" and "status" look like.
    """
    if size <= 0 or global_max <= 1:
        return 0.0, 0.0, 0.0, 0.0
    used_frac = math.log10(size + 1) / math.log10(global_max + 1)
    safe = max(0, size - overdue - warning)
    return used_frac, used_frac * (safe / size), used_frac * (warning / size), used_frac * (overdue / size)


def render_visualization_html(status_trees, max_children, max_depth, title="Folder Visualization"):
    """
    Renders a self-contained, dark-themed HTML page: the same colored
    folder-size tree as the live Visualization tab (green/orange/red for
    safe/warning-window/overdue bytes, log-scaled bar length), but as a
    static file — no JavaScript, no external assets, so it opens in any
    browser with nothing else needed. Used for the Logs-folder export
    (see export_visualization_html); the GUI's own Tkinter rendering is a
    separate implementation (Text-widget tags) but uses the same
    _viz_size_split math so the two always show the same picture.
    """
    roots = sorted(
        ((name, node) for name, node in status_trees.items() if node.size > 0),
        key=lambda kv: kv[1].size, reverse=True,
    )
    global_max = max((node.size for _, node in roots), default=1) or 1

    def esc(s):
        return (str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))

    rows = []

    def emit(label, node, depth):
        used_frac, safe_frac, warn_frac, over_frac = _viz_size_split(
            node.size, node.overdue_size, node.warning_size, global_max
        )
        rows.append(
            '<div class="row" style="padding-left:{indent}px">'
            '<div class="name">{name}</div>'
            '<div class="track">'
            '<div class="seg {safe_cls}" style="width:{safe:.3f}%"></div>'
            '<div class="seg orange" style="width:{warn:.3f}%"></div>'
            '<div class="seg red" style="width:{over:.3f}%"></div>'
            '</div>'
            '<div class="meta">{size}&nbsp;&middot;&nbsp;{count} file(s)</div>'
            '</div>'.format(
                indent=depth * 18, name=esc(label),
                safe_cls="magenta" if node.excluded else "green",
                safe=safe_frac * 100, warn=warn_frac * 100, over=over_frac * 100,
                size=esc(_bytes_fmt(node.size)), count=f"{node.count:,}",
            )
        )
        if depth < max_depth and node.children:
            children = sorted(node.children.items(), key=lambda kv: kv[1].size, reverse=True)
            shown, rest = children[:max_children], children[max_children:]
            for child_name, child_node in shown:
                emit(child_name, child_node, depth + 1)
            if rest:
                rest_size = sum(c.size for _, c in rest)
                rest_count = sum(c.count for _, c in rest)
                rows.append(
                    '<div class="row dim-row" style="padding-left:{indent}px">'
                    '... and {n} more subfolder(s) &nbsp;({size}, {count} file(s))'
                    '</div>'.format(
                        indent=(depth + 1) * 18, n=len(rest),
                        size=esc(_bytes_fmt(rest_size)), count=f"{rest_count:,}",
                    )
                )

    for root_name, node in roots:
        emit(root_name, node, 0)

    body_rows = "\n".join(rows) if rows else '<div class="dim-row">Nothing scanned this run.</div>'

    return """<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8">
<title>{title}</title>
<style>
  :root {{
    --bg:#0d1117; --panel:#12181f; --border:#2a323c; --text:#d8dee9;
    --text-dim:#8b96a5; --green:#4fd67a; --orange:#f5a742; --red:#ff6b6b;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin:0; background:var(--bg); color:var(--text); padding:24px 20px 40px;
    font-family:"SFMono-Regular","Menlo","Consolas","Liberation Mono",monospace;
    font-size:13px;
  }}
  .legend {{ display:flex; gap:16px; font-size:0.78rem; color:var(--text-dim); margin-bottom:14px; }}
  .legend span.swatch {{ display:inline-block; width:10px; height:10px; border-radius:2px; margin-right:6px; vertical-align:middle; }}
  .panel {{ background:var(--panel); border:1px solid var(--border); border-radius:8px; padding:16px 18px; overflow-x:auto; }}
  .row {{ display:flex; align-items:center; white-space:nowrap; line-height:1.7; min-width:600px; }}
  .name {{ flex:0 0 260px; overflow:hidden; text-overflow:ellipsis; }}
  .track {{ flex:1 1 auto; max-width:360px; height:12px; background:rgba(255,255,255,0.05); border-radius:3px; margin:0 10px; overflow:hidden; display:flex; }}
  .seg {{ height:100%; }}
  .seg.green {{ background:var(--green); }}
  .seg.magenta {{ background:{excl_color}; }}
  .seg.orange {{ background:var(--orange); }}
  .seg.red {{ background:var(--red); }}
  .meta {{ flex:0 0 auto; color:var(--text-dim); font-size:0.78rem; min-width:150px; text-align:right; }}
  .dim-row {{ color:var(--text-dim); padding:2px 0 2px 18px; }}
</style></head>
<body>
  <div class="legend">
    <div><span class="swatch" style="background:var(--green)"></span>Not scheduled for deletion</div>
    <div><span class="swatch" style="background:var(--orange)"></span>{upcoming_lbl}</div>
    <div><span class="swatch" style="background:var(--red)"></span>{due_lbl}</div>
    {excl_legend}
  </div>
  <div class="panel">
{rows}
  </div>
</body></html>
""".format(title=esc(title), rows=body_rows, upcoming_lbl=upcoming_label(True), due_lbl=due_label(True),
           excl_color=EXCLUDED_COLOR,
           excl_legend=(f'<div><span class="swatch" style="background:{EXCLUDED_COLOR}"></span>'
                        'Excluded (never deleted)</div>' if any(n.excluded for _, n in roots) else ""))


def render_visualization_email_html(status_trees, max_children, max_depth):
    """
    Renders the same colored folder-size tree as render_visualization_html,
    but as an email-safe HTML fragment meant to be dropped straight into an
    HTML email body: no <style> block, no CSS custom properties (email
    clients strip or mishandle both unpredictably), every color inline and
    literal, bars built from background-colored table cells — the one bar
    technique that survives the wide range of email clients reliably,
    Outlook included. Always the same light palette, since email clients
    don't reliably expose the viewer's own light/dark setting.
    """
    roots = sorted(
        ((name, node) for name, node in status_trees.items() if node.size > 0),
        key=lambda kv: kv[1].size, reverse=True,
    )
    if not roots:
        return '<p style="font-family:Arial,sans-serif;color:#666;">No files left in this folder.</p>'
    global_max = max((node.size for _, node in roots), default=1) or 1

    def esc(s):
        return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    rows = []

    def emit(label, node, depth):
        used_frac, safe_frac, warn_frac, over_frac = _viz_size_split(
            node.size, node.overdue_size, node.warning_size, global_max
        )
        # A table row's cell widths need to add up to a whole 100, unlike
        # CSS percentages which can just be left short of 100.
        safe_pct = round(safe_frac * 100)
        warn_pct = round(warn_frac * 100)
        over_pct = round(over_frac * 100)
        empty_pct = max(0, 100 - safe_pct - warn_pct - over_pct)

        cells = []
        safe_color = EXCLUDED_COLOR if getattr(node, "excluded", False) else "#4fd67a"
        for pct, color in ((safe_pct, safe_color), (warn_pct, "#f0a63a"), (over_pct, "#e0554f"),
                            (empty_pct, "#e8e8ea")):
            if pct > 0:
                cells.append(
                    f'<td width="{pct}%" bgcolor="{color}" '
                    f'style="background-color:{color}; font-size:1px; line-height:10px;">&nbsp;</td>'
                )
        bar_html = (
            '<table role="presentation" width="140" cellpadding="0" cellspacing="0" '
            'style="width:140px; border-collapse:collapse;"><tr>' + "".join(cells) + "</tr></table>"
        )

        indent_px = depth * 16
        rows.append(
            "<tr>"
            f'<td style="width:{indent_px}px; padding:0; font-size:1px; line-height:1px;">&nbsp;</td>'
            f'<td style="padding:3px 8px 3px 0;">{bar_html}</td>'
            f'<td style="padding:3px 12px 3px 0; font-family:Arial,sans-serif; font-size:12px; '
            f'color:#777; white-space:nowrap;">{esc(_bytes_fmt(node.size))} &middot; {node.count:,} file(s)</td>'
            f'<td style="padding:3px 0; font-family:Arial,sans-serif; font-size:13px; '
            f'color:#222; {_PATH_WRAP_CSS}">{_path_html(label)}</td>'
            "</tr>"
        )
        if depth < max_depth and node.children:
            children = sorted(node.children.items(), key=lambda kv: kv[1].size, reverse=True)
            shown, rest = children[:max_children], children[max_children:]
            for child_name, child_node in shown:
                emit(child_name, child_node, depth + 1)
            if rest:
                rest_size = sum(c.size for _, c in rest)
                rest_count = sum(c.count for _, c in rest)
                rows.append(
                    '<tr><td colspan="4" style="padding:2px 0 2px {ind}px; font-family:Arial,sans-serif; '
                    'font-size:12px; color:#999;">... and {n} more subfolder(s) ({size}, {count} '
                    "file(s))</td></tr>".format(
                        ind=(depth + 1) * 16, n=len(rest),
                        size=esc(_bytes_fmt(rest_size)), count=f"{rest_count:,}",
                    )
                )

    for root_name, node in roots:
        emit(root_name, node, 0)

    legend = (
        '<div style="font-family:Arial,sans-serif; font-size:12px; color:#555; margin-bottom:8px;">'
        '<span style="display:inline-block;width:9px;height:9px;background-color:#4fd67a;'
        'margin-right:4px;">&nbsp;</span>Not scheduled for deletion&nbsp;&nbsp;'
        '<span style="display:inline-block;width:9px;height:9px;background-color:#f0a63a;'
        'margin-right:4px;">&nbsp;</span>' + upcoming_label(True) + '&nbsp;&nbsp;'
        '<span style="display:inline-block;width:9px;height:9px;background-color:#e0554f;'
        'margin-right:4px;">&nbsp;</span>' + due_label(True) + ''
        "</div>"
    )
    table = (
        '<table role="presentation" cellpadding="0" cellspacing="0" '
        'style="border-collapse:collapse; width:100%;">' + "".join(rows) + "</table>"
    )
    return legend + table


# Closing text + signature appended to every notification sent to users
# (warnings, final notices, deletion confirmations, owner test emails).
# Edit here to change it; the first line is the closing sentence, then a
# blank line, the greeting, and the signature block below the dashes.
# User guide linked from every user email ("use our guide", shown as a small
# button). Set to "" to drop the link.
USER_GUIDE_URL = "https://jgirstmair.github.io/PoLCleanUpTool/PoL_Data_Management_User_Guide.html"

EMAIL_SIGNATURE = """Should you have any questions or encounter any issues, please use our guide (""" + USER_GUIDE_URL + """) and do not hesitate to contact us at pol_microscopy@tu-dresden.de.

Thank you and happy imaging,

PoL Microscopy
-----------------------------------
Physics of Life (PoL), TU Dresden
Arnoldstraße 18, 01307 Dresden
+49-351-463-41515
https://physics-of-life.tu-dresden.de/polmicro"""


def _signature_html(signature):
    """Renders EMAIL_SIGNATURE for the HTML part: the closing sentence and
    greeting as normal text (email addresses become mailto: links), the block
    after the dashed line in smaller grey type with a thin rule instead of
    the dashes; URLs become links."""
    def esc(x):
        return x.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    lines = signature.split("\n")
    try:
        cut = next(i for i, ln in enumerate(lines) if ln.strip() and set(ln.strip()) == {"-"})
    except StopIteration:
        cut = len(lines)
    top = "\n".join(lines[:cut]).strip()
    block = [ln for ln in lines[cut + 1:] if ln.strip()]

    html = '<div style="margin:22px 0 0; font-family:Arial,sans-serif; font-size:14px; color:#222;">'
    paras = [p for p in top.split("\n\n") if p.strip()]
    # first paragraph (the contact sentence) on its own; the closing lines
    # ("Thank you and happy imaging," / empty line / "PoL Microscopy") stay
    # in one block with a real empty line between them
    if len(paras) > 2:
        paras = [paras[0], "\n\n".join(paras[1:])]
    for para in paras:
        para_html = re.sub(
            r"[A-Za-z0-9_.+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}",
            lambda m: f'<a href="mailto:{m.group(0)}" style="color:#1a5fb4;">{m.group(0)}</a>',
            esc(para),
        ).replace(chr(10), "<br>")
        if USER_GUIDE_URL:
            # "use our guide (URL)" -> "use our guide", styled as a small inline button
            para_html = para_html.replace(
                f"our guide ({esc(USER_GUIDE_URL)})",
                f'<a href="{esc(USER_GUIDE_URL)}" target="_blank" style="display:inline-block; '
                'background:#1a5fb4; color:#ffffff; font-weight:bold; text-decoration:none; '
                'padding:1px 8px; border-radius:4px; font-size:14px; line-height:1.4;">our guide</a>')
        html += f'<p style="margin:0 0 10px;">{para_html}</p>'
    if block:
        rows = []
        for ln in block:
            ln = ln.strip()
            if ln.startswith(("http://", "https://")):
                rows.append(f'<a href="{esc(ln)}" style="color:#1a5fb4;">{esc(ln)}</a>')
            else:
                rows.append(esc(ln))
        html += ('<div style="margin:4px 0 0; padding-top:8px; border-top:1px solid #ccc; '
                 'font-size:12px; line-height:1.5; color:#555; max-width:360px;">'
                 f'<strong style="color:#333;">{rows[0]}</strong><br>' + "<br>".join(rows[1:]) + "</div>")
    return html + "</div>"


def build_owner_notification(intro_text, status_trees, max_children, max_depth, system_name="",
                             extra_text="", extra_html="", show_overview=True, insert_after=None):
    """
    Builds (text_body, html_body) for a concise PROJECTS-owner notification:
    `intro_text` (a short paragraph or two — no long per-file listing),
    followed by the colored visualization at the given depth, instead of the
    plain-text file-by-file "Details" section General/admin notifications
    still get. The first paragraph of intro_text is the greeting ("Dear
    {system} user,"), which already names the system — so there's no
    separate system-name header; instead the greeting itself is shown
    slightly larger and bold in the HTML version so it stands out. The
    plain-text version is just intro_text, for clients that don't render
    HTML. system_name is kept as a parameter for compatibility but unused.
    """
    def esc(s):
        return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    # insert_after: {paragraph text: (text, html)} \u2014 shown right below that paragraph
    insert_after = insert_after or {}
    t_paras = []
    for p_ in intro_text.split("\n\n"):
        t_paras.append(p_)
        if p_ in insert_after:
            t_paras.append(insert_after[p_][0])
    text_body = "\n\n".join(t_paras) + "\n\n" + (f"{extra_text}\n\n" if extra_text else "") + f"{EMAIL_SIGNATURE}\n"

    paragraphs = [p for p in intro_text.split("\n\n") if p.strip()]
    html_paragraphs = []
    for i, para in enumerate(paragraphs):
        if i == 0 and para.startswith("Dear "):
            html_paragraphs.append(
                f'<p style="margin:0 0 12px; font-size:15px; font-weight:bold; color:#333;">{esc(para)}</p>'
            )
        else:
            html_paragraphs.append(
                f'<p style="margin:0 0 10px; {_PATH_WRAP_CSS}">{_text_with_paths_html(para)}</p>'
            )
        if para in insert_after:
            html_paragraphs.append(insert_after[para][1])

    html_body = (
        '<div style="font-family:Arial,sans-serif; font-size:14px; color:#222; max-width:720px;">'
        + "".join(html_paragraphs)
        + (extra_html or "")
        + (render_visualization_email_html(status_trees, max_children, max_depth) if show_overview else "")
        + _signature_html(EMAIL_SIGNATURE)
        + "</div>"
    )
    return text_body, html_body


def _sanitize_filename_part(s):
    """Turns a string (typically an email address) into something safe to
    use inside a filename on Windows/macOS/Linux alike — anything that
    isn't alphanumeric, a dot, dash or underscore becomes an underscore."""
    return re.sub(r"[^A-Za-z0-9.\-_]+", "_", s)


def export_owner_notification_html(entity_name, kind, html_fragment, dry_run=False, base_dir=None):
    """
    Saves a standalone copy of one owner-entity notification email's HTML
    (final notice / warning / deletion confirmation) into the Logs folder,
    named per recipient — a local record of exactly what visualization was
    sent to whom, not just that something was sent. Wraps html_fragment
    (the same fragment actually placed in the email body, from
    build_owner_notification) in a minimal page with the same light
    background the email itself uses, so this is a faithful copy, not a
    re-styled substitute. Returns the path written, or None if the write
    failed — never raises, same never-abort-the-run philosophy as the
    other Logs-folder exports, and called whether or not the send itself
    later succeeds, so a delivery failure doesn't also lose this record.
    """
    base_dir = Path(base_dir) if base_dir else _tool_dir()
    logs_dir = base_dir / "Logs"
    stamp = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
    prefix = "notification_dryrun" if dry_run else "notification"
    safe_name = _sanitize_filename_part(entity_name)
    html = (
        '<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8">'
        f"<title>{entity_name} — {kind}</title></head>"
        '<body style="margin:0; padding:20px; background:#ffffff;">'
        + html_fragment +
        "</body></html>"
    )
    out_path = logs_dir / f"{prefix}_{safe_name}_{kind}_{stamp}.html"
    try:
        logs_dir.mkdir(parents=True, exist_ok=True)
        out_path.write_text(html, encoding="utf-8")
    except OSError:
        return None
    return out_path


def export_visualization_html(status_trees, max_children, depth, dry_run=False, base_dir=None, label=None):
    """
    Writes one self-contained HTML file for the given depth into
    <tool_dir>/Logs/, alongside the plain-text run export — same
    naming/stamp convention as export_run_log, so it's easy to find next
    to that run's other output. Returns the path written, or None if the
    write failed (e.g. a read-only install location) — never raises.
    Triggered manually (the Export button next to the Depth control on the
    Visualization tab), not automatically on every run. `label` (e.g. the
    PROJECTS owner currently selected in the tab) is added to the title and
    the file name when given.
    """
    base_dir = Path(base_dir) if base_dir else _tool_dir()
    logs_dir = base_dir / "Logs"
    stamp = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
    prefix = "visualization_dryrun" if dry_run else "visualization"
    try:
        logs_dir.mkdir(parents=True, exist_ok=True)
    except OSError:
        return None
    title = f"Folder Visualization — depth {depth}"
    if label:
        title += f" — {label}"
        prefix += f"_{_sanitize_filename_part(label)}"
    html = render_visualization_html(status_trees, max_children, depth, title=title)
    out_path = logs_dir / f"{prefix}_depth{depth}_{stamp}.html"
    try:
        out_path.write_text(html, encoding="utf-8")
    except OSError:
        return None
    return out_path


def _render_folder_tree(node, label, max_children, max_depth, indent=0, depth=0):
    """
    Renders one folder-size tree (or subtree) as indented text lines:
    "  label  —  X.X MB, N file(s)", recursing into up to max_children
    subfolders (largest first) at each level, down to max_depth levels, with
    a rolled-up "... and N more subfolder(s)" line for whatever doesn't fit.
    """
    lines = [f"{'  ' * indent}{label}  —  {_bytes_fmt(node.size)}, {node.count} file(s)"]
    if depth < max_depth and node.children:
        children = sorted(node.children.items(), key=lambda kv: kv[1].size, reverse=True)
        shown, rest = children[:max_children], children[max_children:]
        for name, child in shown:
            lines.extend(
                _render_folder_tree(child, name, max_children, max_depth, indent + 1, depth + 1)
            )
        if rest:
            rest_size = sum(c.size for _, c in rest)
            rest_count = sum(c.count for _, c in rest)
            lines.append(
                f"{'  ' * (indent + 1)}... and {len(rest)} more subfolder(s)  "
                f"({_bytes_fmt(rest_size)}, {rest_count} file(s))"
            )
    return lines


def _summarize_by_folder(entries, folders):
    """
    Groups a list of (path, mtime, size, days_until) entries by which of the
    given root folders each file falls under, returning
    [(folder_str, count, total_size), ...] in the same order as `folders`.
    Used to build a compact "folder — N files, X size" header before the
    full per-file listing in an email.
    """
    folder_paths = [Path(f) for f in folders]
    counts = {str(fp): 0 for fp in folder_paths}
    sizes = {str(fp): 0 for fp in folder_paths}
    for path, _mtime, size, _days in entries:
        matched = None
        for fp in folder_paths:
            try:
                path.relative_to(fp)
                matched = str(fp)
                break
            except ValueError:
                continue
        if matched is None:
            matched = str(path.parent)
            counts.setdefault(matched, 0)
            sizes.setdefault(matched, 0)
        counts[matched] += 1
        sizes[matched] += size
    return [(f, counts[f], sizes[f]) for f in counts if counts[f] > 0]


def _folder_summary_block(entries, folders):
    """Renders the 'folder — N files, X size' header lines for an email body."""
    rows = _summarize_by_folder(entries, folders)
    return "\n".join(f"  {folder}  —  {count} file(s), {_bytes_fmt(size)}" for folder, count, size in rows)


def remove_empty_subfolders(root_folders, exclude=None):
    """
    Removes now-empty subfolders under each of root_folders, bottom-up so a
    chain of nested empty folders collapses fully in one pass. Never removes
    a root folder itself (the watched folder / PROJECTS owner folder) — only
    subfolders underneath it. `exclude` (the detected PROJECTS folders, for the
    General entity) is never entered: neither those folders nor anything
    below them is removed here — so an empty new owner folder (or an empty
    PROJECTS folder) is never deleted by the General pass. Returns (removed, failed): failed entries are
    "path -- ERROR: message" strings, e.g. for permission problems.
    """
    removed = []
    failed = []
    for folder in root_folders:
        root_path = Path(folder)
        if not root_path.exists() or not root_path.is_dir():
            continue
        try:
            subdirs = [p for p in root_path.rglob("*") if p.is_dir()]
        except OSError as e:
            failed.append(f"{root_path} -- ERROR listing subfolders: {e}")
            continue
        if exclude:
            ex = [Path(e) for e in exclude]
            subdirs = [d for d in subdirs if not any(d == e or e in d.parents for e in ex)]
        subdirs.sort(key=lambda p: len(p.parts), reverse=True)  # deepest first
        for d in subdirs:
            try:
                if not any(d.iterdir()):
                    d.rmdir()
                    removed.append(str(d))
            except OSError as e:
                failed.append(f"{d} -- ERROR: {e}")
    return removed, failed


def send_email(cfg, subject, body, html_body=None, attachments=None):
    """
    Sends `body` as plain text, or — when html_body is given — a
    multipart/alternative message with both: `body` as the plain-text
    fallback (shown by clients that don't render HTML, and by anything
    that inspects the raw message) and html_body as the preferred part.
    attachments: optional list of (filename, bytes) — sent as files
    (multipart/mixed around the text/HTML part).
    """
    if not cfg["mail_to"].strip():
        raise ValueError("No recipient address configured.")
    if cfg.get("smtp_user") and not cfg.get("smtp_password"):
        if cfg.get("_password_unreadable"):
            raise ValueError(
                "SMTP password not available: it is saved in the system credential store (keyring), but "
                f"this Python ({sys.executable}) cannot read it — probably a different Python/conda "
                "environment without the 'keyring' package. Install it there (pip install keyring) or "
                "re-enter the password in the Email tab and save."
            )
        raise ValueError("SMTP password is empty — enter it in the Email tab and save.")
    if html_body:
        content = MIMEMultipart("alternative")
        # always UTF-8 (base64, wrapped at 76 chars): plain ASCII would otherwise go
        # out as 7-bit with the whole HTML on one line — and mail servers reject
        # lines longer than 998 characters (RFC 5321)
        content.attach(MIMEText(body, "plain", "utf-8"))
        content.attach(MIMEText(html_body, "html", "utf-8"))
    else:
        content = MIMEText(body, "plain", "utf-8")
    if attachments:
        msg = MIMEMultipart("mixed")
        msg.attach(content)
        for filename, data in attachments:
            low = filename.lower()
            if low.endswith((".html", ".htm")):
                part = MIMEBase("text", "html", charset="utf-8")
                part.set_payload(data)
                email_encoders.encode_base64(part)
            else:
                part = MIMEApplication(data, _subtype="csv" if low.endswith(".csv") else "octet-stream")
            part.add_header("Content-Disposition", "attachment", filename=filename)
            msg.attach(part)
    else:
        msg = content
    msg["Subject"] = subject
    # bare address for the SMTP envelope; display name only in the header
    from_addr = parseaddr(cfg["mail_from"] or cfg["smtp_user"])[1]
    msg["From"] = formataddr((MAIL_FROM_NAME, from_addr))
    recipients = [addr.strip() for addr in cfg["mail_to"].split(",") if addr.strip()]
    msg["To"] = ", ".join(recipients)

    # timeout: a blocked port must fail the email, not hang a scheduled run forever
    server = smtplib.SMTP(cfg["smtp_server"], int(cfg["smtp_port"]), timeout=SMTP_TIMEOUT_SECONDS)
    try:
        if cfg["use_ssl"]:
            server.starttls()
        if cfg["smtp_user"]:
            server.login(cfg["smtp_user"], cfg["smtp_password"])
        server.sendmail(from_addr, recipients, msg.as_string())
    finally:
        server.quit()


# --------------------------------------------------------------------------
# Mail queue — lets email GENERATION happen on a machine that can't actually
# reach the SMTP server (e.g. no outbound access on this network), by saving
# every outgoing message to a local file instead of attempting to send it.
# That file can then be exported, moved to a machine where SMTP does work,
# imported there, and sent for real — all without re-running the scan or
# re-deciding anything, since scanning/deletion and email-sending are fully
# decoupled by this mechanism.
# --------------------------------------------------------------------------

MAIL_QUEUE_PATH = Path.home() / ".file_cleanup_mail_queue.json"


def load_mail_queue():
    if MAIL_QUEUE_PATH.exists():
        try:
            with open(MAIL_QUEUE_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except (json.JSONDecodeError, OSError):
            pass
    return []


def save_mail_queue(queue):
    _atomic_write_json(MAIL_QUEUE_PATH, queue)


def queue_email(mail_to, subject, body, html_body=None, attachments=None):
    queue = load_mail_queue()
    entry = {
        "to": mail_to,
        "subject": subject,
        "body": body,
        "queued_at": datetime.now().isoformat(timespec="seconds"),
    }
    if html_body:
        entry["html_body"] = html_body
    if attachments:
        entry["attachments"] = [{"filename": n, "data_b64": base64.b64encode(d).decode("ascii")}
                                for n, d in attachments]
    queue.append(entry)
    save_mail_queue(queue)


def dispatch_email(cfg, subject, body, html_body=None, attachments=None):
    """
    Either sends immediately, or appends to the local mail queue instead —
    controlled by cfg["queue_emails_instead_of_sending"]. Used for the real
    notification pipeline (final notice, warnings, deletion confirmations,
    admin summary). Test-email buttons always call send_email() directly,
    never this, since their whole point is testing actual delivery right now.
    """
    if cfg.get("queue_emails_instead_of_sending", False):
        queue_email(cfg.get("mail_to", ""), subject, body, html_body=html_body, attachments=attachments)
    else:
        send_email(cfg, subject, body, html_body=html_body, attachments=attachments)


def export_mail_queue(dest_path):
    """Copies the current local queue to dest_path. Returns the message count."""
    queue = load_mail_queue()
    _atomic_write_json(Path(dest_path), queue)
    return len(queue)


def import_mail_queue(src_path):
    """Merges messages from src_path into the local queue. Returns the count imported."""
    with open(src_path, "r", encoding="utf-8") as f:
        incoming = json.load(f)
    if not isinstance(incoming, list):
        raise ValueError("That file doesn't look like a mail queue export (expected a list).")
    existing = load_mail_queue()
    save_mail_queue(existing + incoming)
    return len(incoming)


def send_mail_queue(cfg, log=print):
    """
    Attempts to send every message currently in the local queue using cfg's
    SMTP settings. Successfully sent messages are removed; anything that
    fails stays queued for a later retry. Returns (sent_count, failed_count).
    """
    queue = load_mail_queue()
    if not queue:
        log("Mail queue is empty. Nothing to send.")
        return 0, 0

    remaining = []
    sent = 0
    for msg in queue:
        send_cfg = dict(cfg)
        send_cfg["mail_to"] = msg.get("to", "")
        try:
            send_email(
                send_cfg, subject=msg.get("subject", ""), body=msg.get("body", ""),
                html_body=msg.get("html_body"),
                attachments=[(a.get("filename", "attachment"), base64.b64decode(a.get("data_b64", "")))
                             for a in msg.get("attachments") or []] or None,
            )
            log(f"  Sent: {msg.get('subject', '')}  (to {msg.get('to', '')})")
            sent += 1
        except Exception as e:
            log(f"  FAILED (still queued): {msg.get('subject', '')}  (to {msg.get('to', '')}): {e}")
            remaining.append(msg)

    save_mail_queue(remaining)
    log(f"\nMail queue: {sent} sent, {len(remaining)} still queued.")
    return sent, len(remaining)


def send_test_email(cfg):
    """Sends one real test message using the given settings. Touches no folders or files."""
    body = (
        f"{ADMIN_GREETING}\n\n"
        "This is a test message from the File Cleanup tool.\n\n"
        "If you're reading this, the SMTP settings work:\n"
        f"  Server:    {cfg['smtp_server']}:{cfg['smtp_port']}\n"
        f"  STARTTLS:  {cfg['use_ssl']}\n"
        f"  From:      {cfg['mail_from'] or cfg['smtp_user']}\n"
        f"  To:        {cfg['mail_to']}\n"
    )
    send_email(cfg, subject=_subject_tag("[Cleanup]", cfg.get("system_name", "")) + " Test email", body=body)


def send_test_emails_to_owners(cfg, log=print):
    """
    Sends one real test email to every auto-detected PROJECTS owner (i.e.
    every discovered "owner" entity — not General folders, not
    "unassigned" subfolders), previewing the exact concise + colored-
    visualization format real notifications now use. Scans each owner's
    folder to build that preview, but touches no files and no saved state
    or warning history (the saved state file is never loaded or written
    here — each scan starts from a blank slate). Uses the same recipient
    routing as a real run: each owner gets their own test email, and the
    admin (if configured) gets one combined email listing every owner that
    was tested. Returns (sent_count, failed_count).
    """
    set_upcoming_days(cfg)  # colour labels follow the first warning
    entities = discover_entities(cfg)
    owners = [e for e in entities if e["email"]]
    if not owners:
        log("No PROJECTS owner folders found (no subfolders named like an email address).")
        return 0, 0

    max_age_days = int(cfg.get("max_age_days", 42))
    warning_offsets = sorted(set(int(d) for d in cfg.get("warning_offsets_days", [])), reverse=True)
    upcoming_window = max(warning_offsets) if warning_offsets else 0
    max_children = int(cfg.get("folder_tree_max_children", 5))

    sent, failed = 0, 0
    results = []
    for entity in owners:
        recipient_cfg = dict(cfg)
        recipient_cfg["mail_to"] = entity["email"]

        folders = [str(f) for f in entity["folders"]]
        extra_text = extra_html = ""
        combined = False  # Acquisition PC: the table replaces the separate overview
        min_notify = notify_min_kb(cfg) * 1024
        sys_name = cfg.get("system_name", "")
        if entity.get("project_mode"):
            sc = scan_project_owner(folders, cfg, {})
            status_trees = sc["notify_trees"]
            attachment = _proc_full_list(sc["units"], sc["naming"], folders, min_notify, sys_name)
            extra_text, extra_html = _project_table(sc["units"], sc["naming"], cfg, for_user=True,
                                                    trees=status_trees, folders=folders, min_notify=min_notify)
            combined = bool(sc["units"])
            if attachment:
                extra_text += f"\n\nEvery file, with its deletion date, is listed in the attached file {attachment[0]}."
                extra_html += (f'<div style="font-size:12px; color:#6b7280; margin:-6px 0 14px;">Every file, with '
                               f'its deletion date, is listed in the attached file <b>{attachment[0]}</b>.</div>')
        else:
            _, t_final, t_upcoming, _, _, _, _, status_trees = scan_folder_set(
                folders, max_age_days, warning_offsets, upcoming_window, {},
                max_workers=int(cfg.get("scan_workers", 1)),
                min_notify_size=min_notify, min_notice_days=min_notice_days(cfg),
            )
            attachment = _acq_full_list(folders, t_final, t_upcoming, min_notify, sys_name)
            extra_text, extra_html = _acq_folder_table(
                folders, t_final, t_upcoming, status_trees, min_notify,
                attachment_name=attachment[0] if attachment else None)
            combined = bool(extra_html)
        text_body, html_body = build_owner_notification(
            f"{_user_greeting(cfg.get('system_name', ''))}\n\n"
            "This is a test notification.\n\n"
            "You're receiving this because a folder named after your email address was "
            f"found under a PROJECTS folder: {', '.join(folders)}\n\n"
            "If you're reading this, notifications for this folder are addressed correctly "
            "— this is what a real notification will look like. No files have been "
            "affected by this test.",
            status_trees, max_children, 2, system_name=cfg.get("system_name", ""),
            extra_text=extra_text, extra_html=extra_html, show_overview=not combined,
        )
        try:
            subject = _subject_tag("[Cleanup TEST]", cfg.get("system_name", "")) + " Notification test for your folder"
            send_email(recipient_cfg, subject=subject, body=text_body, html_body=html_body,
                       attachments=[attachment] if attachment else None)
            log(f"  Sent to {entity['email']}")
            results.append(f"  - {entity['email']}  ({', '.join(folders)})")
            sent += 1
        except Exception as e:
            log(f"  FAILED for {entity['email']}: {e}")
            results.append(f"  - {entity['email']}  ({', '.join(folders)})  — FAILED: {e}")
            failed += 1

    if cfg.get("cc_admin_on_project_emails", True) and cfg.get("mail_to", "").strip():
        try:
            send_email(
                cfg,
                subject=_subject_tag("[Cleanup TEST]", cfg.get("system_name", ""))
                        + f" Notification test — {len(owners)} PROJECTS user(s)",
                body=f"{ADMIN_GREETING}\n\n"
                     f"This is an overview of the test notifications sent to {len(owners)} PROJECTS user(s) "
                     f"({sent} sent, {failed} failed). No files have been affected by this test.\n\n"
                     + "\n".join(results) + "\n",
            )
            log("  Admin overview of the test notifications sent.")
        except Exception as e:
            log(f"  FAILED to send admin overview: {e}")

    log(f"\nTest notifications: {sent} sent, {failed} failed, {len(owners)} owner folder(s) found.")
    return sent, failed


# System folders at a drive/share root that are never scanned, reported or cleaned
SYSTEM_FOLDER_NAMES = {"$recycle.bin", "system volume information", "recycler", ".trashes",
                       ".spotlight-v100", ".fseventsd", ".trash", "lost+found", ".recycle", "#recycle"}


def _walk_files(root, exclude_keys):
    """
    Walks `root` with os.scandir and yields (DirEntry, rel_dir_parts) for
    every non-directory entry. Fast path compared to Path.rglob + stat:
      - file vs. folder is decided from the directory listing itself
        (no extra request per entry, and folders are never stat'ed);
      - folders in `exclude_keys` (the PROJECTS folders, for the General
        pass) are never entered at all, instead of being walked and every
        file inside them stat'ed and then thrown away;
      - symlinked folders are not followed — same as Path.rglob before.
    Unreadable folders are skipped silently, as before.
    """
    stack = [(str(root), ())]
    while stack:
        dir_path, rel = stack.pop()
        try:
            it = os.scandir(dir_path)
        except OSError:
            continue
        with it:
            for entry in it:
                try:
                    is_dir = entry.is_dir(follow_symlinks=False)
                except OSError:
                    continue
                if is_dir:
                    if entry.name.lower() in SYSTEM_FOLDER_NAMES:
                        continue  # recycle bin, volume info, ... — never user data
                    if exclude_keys and os.path.normcase(os.path.abspath(entry.path)) in exclude_keys:
                        continue
                    stack.append((entry.path, rel + (entry.name,)))
                else:
                    yield entry, rel


def _stat_entry(item):
    """
    size + mtime for one directory entry (the per-file work handed to the
    scan worker threads). Regular files only; a symlink counts if it points
    to a regular file, as before. On Windows the listing already carries
    size/date, so this costs no extra request there.
    """
    entry, rel = item
    try:
        st = entry.stat(follow_symlinks=True)
    except OSError:
        return None
    if not stat_module.S_ISREG(st.st_mode):
        return None
    return entry, rel, datetime.fromtimestamp(st.st_mtime), st.st_size


def _apply_min_notice(days_until, rec, warned, min_notice, now):
    """
    Effective days left, honouring the minimum time between the FIRST warning
    email and deletion. Returns (effective_days_until, first_notified_iso or None).
      - already warned: deletion no earlier than first warning + min_notice days
        (records from before this setting existed count from today — safe side)
      - never warned yet: if the normal date is closer than min_notice days (or
        already past), it moves to today + min_notice — the email sent now
        quotes that date.
    """
    if min_notice <= 0:
        return days_until, (rec or {}).get("first_notified")
    first = (rec or {}).get("first_notified") if warned else None
    if warned:
        if not first:
            first = now.isoformat()
        try:
            f_date = datetime.fromisoformat(first).date()
        except ValueError:
            f_date = now.date()
        grace = (f_date + timedelta(days=min_notice) - now.date()).days
        return max(days_until, grace), first
    return max(days_until, min_notice), None


def _next_warning(eff_days, warned, offsets):
    """The warning to send now (or None) and the updated warned set. All
    offsets at or above the days left are covered by this one email, so a
    file found late gets ONE warning, not the skipped ones on the next runs."""
    due = [o for o in offsets if eff_days <= o and o not in warned]
    if not due:
        return None, warned
    return max(due), warned | {o for o in offsets if o >= eff_days}


def scan_folder_set(folders, max_age_days, warning_offsets, upcoming_window, state, max_workers=1,
                     exclude=None, min_notify_size=0, executor=None, min_notice_days=0,
                     delete_overdue_now=False):
    """
    Walks the given folders once. `exclude`, if given, is a list of Path
    objects (typically auto-detected PROJECTS folders — see
    discover_entities) skipped entirely during this walk: those folders
    are never even entered here (see _walk_files), on the assumption that they're being
    scanned separately as its own entity instead, so it isn't counted
    twice. Returns:
      to_delete:     [(path, mtime, size, days_until), ...]  overdue AND already warned at least once
                     (and, with min_notice_days, at least that long after the first warning)
      final_notice:  [(path, mtime, size, days_until), ...]  overdue but NEVER warned before —
                     held back this run, emailed instead, deleted on a later run. Only used
                     when min_notice_days is 0; otherwise such files get a normal warning
                     whose date is today + min_notice_days.
      upcoming:      [(path, mtime, size, days_until), ...]  0 < days_until <= upcoming_window
      warn_buckets:  {offset: [(path, mtime, size, days_until), ...]}  newly reached this run — at
                     most ONE warning per file per run; all larger offsets count as covered by
                     it (see _next_warning)
      new_state:     updated per-file warning-history dict (not yet saved)
      folder_trees:  {folder: _FolderNode} one folder-size tree per root in `folders`, covering
                     only files that are overdue (to_delete + final_notice combined) — i.e. it
                     decomposes exactly the "already past the threshold" total into the
                     subfolders it actually lives in. Free to build here: every overdue
                     file's relative path is already known at that point.
      status_trees:  {folder: _FolderNode} one tree per root, covering EVERY file scanned (any
                     age) — each node's .size is the folder's total bytes, .overdue_size the
                     portion already past the threshold, .warning_size the portion inside the
                     warning window (0 < days_until <= upcoming_window); the remainder
                     (.size - .overdue_size - .warning_size) is "safe". Backs the color-coded
                     Visualization tab. Same free-bookkeeping story as folder_trees.
      notify_trees:  like status_trees, but only files >= min_notify_size bytes — used for the
                     visualizations inside notification emails, so tiny files stay out of them.

    max_workers: how many threads run the per-file stat() calls (see
    _stat_entry) concurrently. This only helps because stat() is
    I/O-bound and releases the GIL while it waits on the OS/network — it's
    most useful on network shares, where per-call round-trip latency, not
    CPU, is the bottleneck; on a fast local SSD it may not matter much.
    Directory listing itself (_walk_files) stays a single sequential walk per
    folder — only the stat calls on the files it yields are parallelized.
    On Windows the listing already includes size/date, so no worker threads
    are used there at all.

    days_until is always the EFFECTIVE days left: the normal date from the
    file's age, moved back where needed so deletion is never sooner than
    min_notice_days after the first warning email (see _apply_min_notice).
    Emails quote this effective date.

    A file is only ever placed in to_delete (and therefore actually removed) if it
    has warning history already on record — either from a prior warning, or from a
    final_notice sent in an earlier run. This guarantees no file is ever deleted
    without at least one prior email about it, even a file that's already older
    than the threshold the very first time it's scanned (e.g. a pre-existing
    backlog when the tool is first pointed at a folder). A warning whose email
    fails is not recorded (process_entity drops it), so it is sent again.
    """
    now = datetime.now()
    to_delete = []
    final_notice = []
    upcoming = []
    warn_buckets = {offset: [] for offset in warning_offsets}
    new_state = {}
    folder_trees = {folder: _FolderNode() for folder in folders}
    status_trees = {folder: _FolderNode() for folder in folders}
    # Same as status_trees but only files >= min_notify_size — what the
    # visualizations inside notification emails are drawn from.
    notify_trees = {folder: _FolderNode() for folder in folders}
    exclude_keys = {os.path.normcase(os.path.abspath(str(ex))) for ex in (exclude or [])}

    for folder in folders:
        p = Path(folder)
        if not p.exists():
            continue
        # Resolved ONCE per watched folder; each file's history key is then
        # built from it + the file's relative location — identical to the
        # old per-file f.resolve(), without re-checking every folder level
        # of every single path.
        root_resolved = p.resolve()

        candidates = _walk_files(p, exclude_keys)
        if executor is not None and os.name != "nt":
            # shared per-drive worker pool (see prescan_entities)
            results = list(executor.map(_stat_entry, candidates))
        elif max_workers and max_workers > 1 and os.name != "nt":
            with ThreadPoolExecutor(max_workers=max_workers) as pool:
                results = list(pool.map(_stat_entry, candidates))
        else:
            results = map(_stat_entry, candidates)

        for result in results:
            if result is None:
                continue
            entry, rel_parts, mtime, size = result
            f = Path(entry.path)

            if entry.is_symlink():
                key = str(f.resolve())  # rare: keep the old key (the link's target)
            else:
                key = str(root_resolved.joinpath(*rel_parts, entry.name))
            age_days = (now - mtime).days
            days_until = max_age_days - age_days

            rec = state.get(key)
            if rec and rec.get("mtime") != mtime.isoformat():
                rec = None  # file replaced/modified since last seen -> reset warnings
            warned = set(rec["warned"]) if rec else set()
            # Initial cleanup (one-time): past the retention period = deleted now,
            # without warning, final notice or minimum notice.
            force_now = delete_overdue_now and days_until <= 0
            if not force_now:
                days_until, first_notified = _apply_min_notice(days_until, rec, warned, min_notice_days, now)
            else:
                first_notified = None

            is_overdue = days_until <= 0
            is_warning = (not is_overdue) and upcoming_window and days_until <= upcoming_window
            # bars: red = due within DUE_SOON_DAYS, orange = later in the warning window
            red = days_until < DUE_SOON_DAYS
            orange = (not red) and bool(upcoming_window) and days_until <= upcoming_window
            _tree_add(
                status_trees[folder], rel_parts, size,
                overdue=(size if red else 0),
                warning=(size if orange else 0),
            )
            if size >= min_notify_size:
                _tree_add(
                    notify_trees[folder], rel_parts, size,
                    overdue=(size if red else 0),
                    warning=(size if orange else 0),
                )

            if is_overdue:
                if warned or force_now:
                    to_delete.append((f, mtime, size, days_until))
                    # no new_state entry: file is about to be deleted, nothing to track
                else:
                    # only reachable with min_notice_days = 0 (old behavior)
                    final_notice.append((f, mtime, size, days_until))
                    new_state[key] = {"mtime": mtime.isoformat(), "warned": sorted(warned | {0}),
                                      "first_notified": now.isoformat()}
                _tree_add(folder_trees[folder], rel_parts, size)
                continue

            if is_warning:
                upcoming.append((f, mtime, size, days_until))

            # One warning per file per run: the largest offset newly reached. All
            # larger offsets count as covered by it, so a file found late (e.g.
            # 3 days before deletion) gets ONE email now instead of the skipped
            # 21-/14-/7-day warnings on the following runs.
            offset, warned = _next_warning(days_until, warned, warning_offsets)
            if offset is not None:
                warn_buckets[offset].append((f, mtime, size, days_until))
                if not first_notified:
                    first_notified = now.isoformat()

            new_state[key] = {"mtime": mtime.isoformat(), "warned": sorted(warned)}
            if first_notified and warned:
                new_state[key]["first_notified"] = first_notified

    return to_delete, final_notice, upcoming, warn_buckets, new_state, folder_trees, status_trees, notify_trees


def build_folder_breakdown_text(folder_trees, folders, max_children, max_depth):
    """
    Renders the per-entity "where do the overdue files actually live" tree:
    one _render_folder_tree call per watched root in `folders` that has any
    overdue bytes at all. Returns None if every root's tree is empty.
    """
    lines = []
    for folder in folders:
        node = folder_trees.get(folder)
        if node and node.size:
            lines.extend(_render_folder_tree(node, str(folder), max_children, max_depth))
    if not lines:
        return None
    return "\n".join(f"  {line}" for line in lines)



def _merge_scan_results(parts, warning_offsets):
    """Combines several scan_folder_set() results (one per folder) into one,
    exactly as if scan_folder_set had been called with all folders at once."""
    to_delete, final_notice, upcoming = [], [], []
    warn_buckets = {offset: [] for offset in warning_offsets}
    new_state, folder_trees, status_trees, notify_trees = {}, {}, {}, {}
    for td, fn, up, wb, ns, ft, st, nt in parts:
        to_delete += td
        final_notice += fn
        upcoming += up
        for offset, entries in wb.items():
            warn_buckets.setdefault(offset, []).extend(entries)
        new_state.update(ns)
        folder_trees.update(ft)
        status_trees.update(st)
        notify_trees.update(nt)
    return to_delete, final_notice, upcoming, warn_buckets, new_state, folder_trees, status_trees, notify_trees


def _drive_key(folder):
    """Identifies the physical drive / mounted share a folder lives on (the
    device id the OS reports), so folders on the same drive can be scanned
    one after another and different drives at the same time."""
    try:
        return os.stat(folder).st_dev
    except OSError:
        return ("unavailable", str(folder))


def prescan_entities(entities, cfg, max_age_days, warning_offsets, upcoming_window, state,
                     log=print, progress_callback=None):
    """
    Scans every entity's folders up front and returns one scan result per
    entity (same order as `entities`). Folders are grouped by drive: each
    drive is worked through one folder after another (running two scans on
    one disk would only make it jump back and forth), while different drives
    — or different network shares — are scanned at the same time, each with
    its own "Parallel scan workers". Scanning only READS: it never changes
    files, the history or sends anything, so doing it in parallel is safe;
    all notifications and deletions still happen afterwards, one entity at a
    time, in the usual order.
    """
    min_notify = notify_min_kb(cfg) * 1024
    workers = int(cfg.get("scan_workers", 1))

    units = []  # (entity index, folder, exclude)
    for idx, entity in enumerate(entities):
        if entity.get("naming_only") or entity.get("excluded"):
            continue  # nothing to scan here (file issues / excluded folders are handled on their own)
        if entity.get("project_mode"):
            # Processing PC owner: one scan over all of this owner's folders
            units.append((idx, str(entity["folders"][0]), None))
            continue
        for folder in entity["folders"]:
            units.append((idx, str(folder), entity.get("exclude")))

    groups = {}
    for unit in units:
        groups.setdefault(_drive_key(unit[1]), []).append(unit)

    results = {}
    done = [0]
    lock = threading.Lock()

    def scan_one(unit, stat_pool=None):
        idx, folder, exclude = unit
        if entities[idx].get("project_mode"):
            res = scan_project_owner([str(f) for f in entities[idx]["folders"]], cfg, state)
        else:
            res = scan_folder_set(
                [folder], max_age_days, warning_offsets, upcoming_window, state,
                max_workers=workers, exclude=exclude, min_notify_size=min_notify, executor=stat_pool,
                min_notice_days=min_notice_days(cfg),
                delete_overdue_now=bool(cfg.get("_initial_cleanup") and entities[idx].get("email")),
            )
        with lock:
            results[(idx, folder)] = res
            done[0] += 1
            if progress_callback:
                progress_callback(done[0], len(units), f"scanning {Path(folder).name or folder}")

    def folders_at_once(group):
        return max(1, min(workers, len(group)))

    def scan_group(group):
        # With several folders on one drive (typically the PROJECTS user
        # folders), up to `workers` of them are WALKED at the same time — so
        # the folder listings overlap too, not only the per-file checks —
        # and all of them share one pool of `workers` threads for the
        # per-file checks. A big folder therefore still gets all workers
        # once the smaller ones are done. With a single folder (or
        # workers = 1) this is the plain per-file parallelism as before.
        # Folders start in their normal order, so the General folder
        # (usually the biggest) starts first.
        at_once = folders_at_once(group)
        if at_once == 1:
            for unit in group:
                scan_one(unit)
            return
        with ThreadPoolExecutor(max_workers=workers) as stat_pool, \
                ThreadPoolExecutor(max_workers=at_once) as walkers:
            list(walkers.map(lambda u: scan_one(u, stat_pool), group))

    parallel = bool(cfg.get("scan_drives_in_parallel", True)) and len(groups) > 1
    started = datetime.now()
    most = max((folders_at_once(g) for g in groups.values()), default=1)
    if most > 1:
        log(f"Scanning up to {most} folders per drive at the same time ({workers} workers).")
    if parallel:
        log(f"Scanning {len(groups)} drive(s)/share(s) at the same time...")
        with ThreadPoolExecutor(max_workers=len(groups)) as pool:
            list(pool.map(scan_group, groups.values()))
    else:
        for group in groups.values():
            scan_group(group)
    log(f"Scan finished in {(datetime.now() - started).total_seconds():.1f} s "
        f"({len(units)} folder(s) on {len(groups)} drive(s)/share(s)).")

    out = []
    for idx, entity in enumerate(entities):
        if entity.get("naming_only") or entity.get("excluded"):
            out.append(None)
        elif entity.get("project_mode"):
            out.append(results[(idx, str(entity["folders"][0]))])
        else:
            out.append(_merge_scan_results(
                [results[(idx, str(f))] for f in entity["folders"]], warning_offsets
            ))
    return out


def process_entity(
    entity, cfg, max_age_days, warning_offsets, upcoming_window, state, log, dry_run, send_emails,
    label_as_test=True, results_log=None, split_results=False, scan_result=None,
):
    """
    Acquisition PC handling of one entity (the General folders, one PROJECTS
    owner, or one unassigned PROJECTS subfolder) — and, in Processing PC mode,
    of the General folders only (owners there go to process_project_entity).
    Sends the final-notice / warning / deletion emails for this run (one per
    kind), deletes files that are due, and returns
    (report, new_state, status_trees, folder_trees, folders). If any
    notification email fails, the files' history is left as it was, so they
    are notified again next run instead of counting as warned.
    """
    results_log = results_log or log
    folders = [str(f) for f in entity["folders"]]
    min_notify = notify_min_kb(cfg) * 1024
    if scan_result is None:
        scan_result = scan_folder_set(
            folders, max_age_days, warning_offsets, upcoming_window, state,
            max_workers=int(cfg.get("scan_workers", 1)), exclude=entity.get("exclude"),
            min_notify_size=min_notify, min_notice_days=min_notice_days(cfg),
            delete_overdue_now=bool(cfg.get("_initial_cleanup") and entity.get("email")),
        )
    to_delete, final_notice, upcoming, warn_buckets, new_state, folder_trees, status_trees, notify_trees = (
        scan_result
    )

    due_size = sum(s for _, _, s, _ in to_delete)
    upcoming_size = sum(s for _, _, s, _ in upcoming)
    final_notice_size = sum(s for _, _, s, _ in final_notice)
    subject_prefix = _subject_tag(
        "[Cleanup TEST]" if (dry_run and label_as_test) else "[Cleanup]", cfg.get("system_name", "")
    )

    recipient_cfg = dict(cfg)
    if entity["email"]:
        # Owner emails go to the owner only. The admin is informed through
        # the PROJECTS details in the run summary email (see
        # build_admin_digest), not a CC of every individual owner email.
        recipient_cfg["mail_to"] = entity["email"]

    # Unassigned PROJECTS subfolders would normally each get their own admin
    # email. With "Report PROJECTS users to the admin" on, they're listed in
    # the PROJECTS details of the admin email instead.
    to_digest_only = bool(
        entity.get("unassigned") and cfg.get("cc_admin_on_project_emails", True)
        and cfg.get("mail_to", "").strip()
    )
    in_digest = bool(entity["email"]) or to_digest_only

    # One entry per notification this entity got this run — (line, details) —
    # collected for the admin's PROJECTS details. details: file lines, only
    # kept for unassigned folders (the admin is the one who has to act there).
    owner_notices = []

    def _note(line, error=None, details=None):
        if in_digest:
            if error is not None:
                line = f"{line}  — email FAILED: {error}"
            owner_notices.append((line, details if to_digest_only else None))

    # The General folders' own admin emails are off by default: the run
    # summary already covers them.
    general_silent = (
        not entity["email"] and not entity.get("unassigned")
        and not cfg.get("send_general_folder_emails", False)
    )

    def _send(subject, body, html_body, line, details, attachments=None):
        """Sends one notification, or — for unassigned folders in digest
        mode — only records it for the digest; for the General folders
        (unless enabled) sends nothing. Raises on send failure."""
        if to_digest_only:
            _note(line, details=details)
            return
        if general_silent:
            return
        dispatch_email(recipient_cfg, subject=subject, body=body, html_body=html_body, attachments=attachments)
        _note(line)

    if to_delete or final_notice or any(warn_buckets.values()):
        log(f"--- {entity['name']} ({', '.join(folders)}) ---")

    if to_delete or final_notice:
        breakdown = build_folder_breakdown_text(
            folder_trees, folders,
            max_children=int(cfg.get("folder_tree_max_children", 5)),
            max_depth=int(cfg.get("folder_tree_max_depth", 3)),
        )
        if breakdown:
            # The entity header just above already gives this context when
            # results_log falls back to log (headless callers, one merged
            # stream) — only repeat it here when they're genuinely two
            # separate destinations (the GUI's split Log/Results tabs),
            # where the Results tab needs its own entity marker.
            header = f"--- {entity['name']} ---\n" if split_results else ""
            results_log(f"{header}Folder breakdown (files already past the age threshold):\n" + breakdown)

    # SAFETY: files outside PROJECTS folders (the General entity) are only
    # ever deleted when explicitly enabled. Otherwise report-only: nothing
    # deleted, no notifications, and no warning history kept for them — so
    # if deletion is enabled later, those files still get a final notice
    # first instead of being deleted immediately.
    if entity.get("general") and not cfg.get("delete_outside_projects", False):
        overdue = to_delete + final_notice
        overdue_size = sum(e[2] for e in overdue)
        if overdue:
            log(f"  Outside PROJECTS folders: {len(overdue)} file(s) ({_bytes_fmt(overdue_size)}) past the "
                f"{max_age_days}-day threshold — NOT deleted (deletion outside PROJECTS is disabled)")
        drop_keys = set(new_state) | {str(e[0].resolve()) for e in to_delete}
        report = {
            "name": entity["name"],
            "due_count": 0, "due_size": 0,
            "final_notice_count": 0, "final_notice_size": 0,
            "upcoming_count": 0, "upcoming_size": 0,
            "deleted_count": 0, "deleted_size": 0,
            "delete_failed_count": 0, "delete_failed_size": 0,
            "removed_folders_count": 0, "removed_folders_failed_count": 0,
            "outside_projects_overdue_count": len(overdue),
            "outside_projects_overdue_size": overdue_size,
            "owner_email": None, "in_digest": False, "unassigned": False,
            "owner_folders": folders, "owner_notices": [],
            "owner_total_size": 0, "owner_warning_size": 0, "owner_overdue_size": 0,
            "notify_trees": notify_trees,
        }
        # None = "forget this key" (see run_cleanup)
        return report, {k: None for k in drop_keys}, status_trees, folder_trees, folders

    is_owner = bool(entity["email"])
    owner_viz_children = int(cfg.get("folder_tree_max_children", 5))
    owner_viz_depth = 2  # fixed, per the concise owner-notification design

    # Owner warning / final-notice emails: a table of every first-level folder
    # with data due (most urgent first) and the full file list as an attachment.
    acq_attachment = None
    acq_table_text = acq_table_html = ""
    if is_owner and send_emails and (final_notice or any(warn_buckets.values())):
        acq_attachment = _acq_full_list(folders, final_notice, upcoming, min_notify, cfg.get("system_name", ""))
        acq_table_text, acq_table_html = _acq_folder_table(
            folders, final_notice, upcoming, notify_trees, min_notify,
            attachment_name=acq_attachment[0] if acq_attachment else None)

    send_failed = []
    if final_notice:
        # max(d, 1): these files are held back this run, so list the date of the
        # next run they'll actually be deleted on rather than "overdue".
        final_notice_date = _deletion_date(0)
        # Only files >= the notification size limit go into the email.
        nf = [e for e in final_notice if e[2] >= min_notify]
        nf_size = sum(e[2] for e in nf)
        listing = "\n".join(_fmt_entry_sized(p, m, s, max(d, 1)) for p, m, s, d in nf)
        summary_block = _folder_summary_block(nf, folders)
        final_line = (f"Final notice: {len(nf)} file(s) ({_bytes_fmt(nf_size)}) are past "
                      f"the end of their {max_age_days}-day storage period — due for deletion on the next "
                      f"scheduled run ({final_notice_date})")
        log(f"  {len(final_notice)} file(s) ({_bytes_fmt(final_notice_size)}) already past the "
            f"{max_age_days}-day threshold with no prior warning — sending final notice, "
            f"NOT deleting this run")
        if send_emails and nf:
            try:
                if is_owner:
                    text_body, html_body = build_owner_notification(
                        f"{_user_greeting(cfg.get('system_name', ''))}\n\n"
                        f"This is a notification that {len(nf)} file(s) "
                        f"({_bytes_fmt(nf_size)}) in your folder have exceeded the "
                        f"{max_age_days}-day retention period and are due for deletion on the next "
                        f"scheduled run ({final_notice_date}). Please note that this is a one-time final notice.\n\n"
                        f"If you'd like to keep these files, please move them today.",
                        notify_trees, owner_viz_children, owner_viz_depth,
                        system_name=cfg.get("system_name", ""),
                        extra_text=acq_table_text, extra_html=acq_table_html,
                        show_overview=not acq_table_html,
                    )
                    notif_path = export_owner_notification_html(
                        entity["name"], "final_notice", html_body, dry_run=dry_run
                    )
                    if notif_path:
                        log(f"  Notification HTML exported to {notif_path}")
                else:
                    text_body = (
                        f"{ADMIN_GREETING}\n\n"
                        f"This is a notification that the following folder(s) contain files that "
                        f"have exceeded the {max_age_days}-day retention period and are due for deletion "
                        f"on the next scheduled run ({final_notice_date}). Please note that "
                        f"this is a one-time final notice.\n\n"
                        f"Summary:\n{summary_block}\n\n"
                        f"Details:\n\n{listing}\n\n"
                        f"If you'd like to keep these files, please move them today."
                    )
                    html_body = None
                _send(
                    f"{subject_prefix} {len(nf)} file(s) ({_bytes_fmt(nf_size)}) "
                    f"have exceeded the {max_age_days}-day retention period",
                    text_body, html_body, final_line, listing.split("\n"),
                    attachments=[acq_attachment] if (is_owner and acq_attachment) else None,
                )
            except Exception as e:
                _note(final_line, e)
                send_failed.append(e)
                log(f"  WARNING: failed to send final-notice email for {entity['name']}: {e}")

    for offset in warning_offsets:
        entries = warn_buckets.get(offset, [])
        if not entries:
            continue
        listing = "\n".join(_fmt_entry_sized(p, m, s, d) for p, m, s, d in entries)
        summary_block = _folder_summary_block(entries, folders)
        entries_size = sum(s for _, _, s, _ in entries)
        # A bucket can mix files with different remaining time (e.g. a file
        # first seen already close to its deadline lands in the largest
        # offset it hasn't been warned for), so quote the earliest real
        # deletion date rather than the configured offset.
        due_date = _deletion_date(min(d for _, _, _, d in entries))
        warn_line = (f"Warning: {len(entries)} file(s) ({_bytes_fmt(entries_size)}) have reached the end "
                     f"of their storage period — due for deletion on {due_date}")
        log(f"  {len(entries)} file(s) ({_bytes_fmt(entries_size)}) reaching the {offset}-day warning")
        # Only files >= the notification size limit go into the email.
        entries = [e for e in entries if e[2] >= min_notify]
        if not entries:
            continue
        listing = "\n".join(_fmt_entry_sized(p, m, s, d) for p, m, s, d in entries)
        summary_block = _folder_summary_block(entries, folders)
        entries_size = sum(s for _, _, s, _ in entries)
        due_date = _deletion_date(min(d for _, _, _, d in entries))
        warn_line = (f"Warning: {len(entries)} file(s) ({_bytes_fmt(entries_size)}) have reached the end "
                     f"of their storage period — due for deletion on {due_date}")
        if send_emails:
            try:
                if is_owner:
                    text_body, html_body = build_owner_notification(
                        f"{_user_greeting(cfg.get('system_name', ''))}\n\n"
                        f"This is a notification that {len(entries)} file(s) "
                        f"({_bytes_fmt(entries_size)}) in your folder have reached the end of their "
                        f"storage period and are due for deletion on {due_date}.\n\n"
                        f"If you'd like to keep these files, please move them soon.",
                        notify_trees, owner_viz_children, owner_viz_depth,
                        system_name=cfg.get("system_name", ""),
                        extra_text=acq_table_text, extra_html=acq_table_html,
                        show_overview=not acq_table_html,
                    )
                    notif_path = export_owner_notification_html(
                        entity["name"], f"warning_{offset}d", html_body, dry_run=dry_run
                    )
                    if notif_path:
                        log(f"  Notification HTML exported to {notif_path}")
                else:
                    text_body = (
                        f"{ADMIN_GREETING}\n\n"
                        f"This is a notification that the following files have reached the end "
                        f"of their storage period and are due for deletion on {due_date}.\n\n"
                        f"Summary:\n{summary_block}\n\n"
                        f"Details:\n\n{listing}"
                    )
                    html_body = None
                _send(
                    f"{subject_prefix} {len(entries)} file(s) ({_bytes_fmt(entries_size)}) "
                    f"due for deletion on {due_date}",
                    text_body, html_body, warn_line, listing.split("\n"),
                    attachments=[acq_attachment] if (is_owner and acq_attachment) else None,
                )
            except Exception as e:
                _note(warn_line, e)
                send_failed.append(e)
                log(f"  WARNING: failed to send {offset}-day warning email for {entity['name']}: {e}")

    if send_failed:
        # SAFETY: a notification that never arrived must not count as sent —
        # otherwise a file could be deleted later without the user ever having
        # been told. Keep the previous history for every file whose record
        # changed this run, so the warnings/final notice go out again next run.
        reverted = 0
        for key in list(new_state):
            if new_state[key] != state.get(key):
                del new_state[key]  # the run keeps the old record (or none)
                reverted += 1
        log(f"  Email failed — {reverted} file(s) NOT marked as notified; they will be notified again next run.")

    deleted, failed = [], []
    if to_delete:
        listing = "\n".join(_fmt_entry_sized(p, m, s, d) for p, m, s, d in to_delete)
        log(f"  {len(to_delete)} file(s) ({_bytes_fmt(due_size)}) due for deletion:\n{listing}")

    if not dry_run:
        for f, mtime, size, _d in to_delete:
            try:
                _unlink_forced(f)
                deleted.append((str(f), size))
            except OSError as e:
                failed.append(f"{f} -- ERROR: {e}")
                new_state[str(f.resolve())] = {"mtime": mtime.isoformat(), "warned": warning_offsets,
                                               "first_notified": datetime(2000, 1, 1).isoformat()}

        # visualizations / status from here on show the folder AFTER this run
        for p_, s_ in deleted:
            _tree_remove_deleted(status_trees, folders, p_, s_)
            if s_ >= min_notify:
                _tree_remove_deleted(notify_trees, folders, p_, s_)

        if deleted or failed:
            deleted_size = sum(s for _, s in deleted)
            log(f"  Deleted {len(deleted)} of {len(to_delete)} file(s) ({_bytes_fmt(deleted_size)}).")
            if failed:
                log("  FAILED:\n" + "\n".join(failed))

        # The email only mentions files >= the notification size limit;
        # failures are always reported, whatever their size — but to the
        # admin only: the user can't fix permissions, so they are not told.
        n_deleted = [(p_, s_) for p_, s_ in deleted if s_ >= min_notify]
        if failed and is_owner:
            if in_digest:
                owner_notices.append((
                    f"Could NOT be deleted: {len(failed)} file(s) \u2014 will retry next run "
                    f"(user not emailed about this)", list(failed)))
        if n_deleted or (failed and not is_owner):
            n_deleted_size = sum(s_ for _, s_ in n_deleted)
            n_paths = {p_ for p_, _ in n_deleted}
            n_entries = [(f, m, s, d) for f, m, s, d in to_delete if str(f) in n_paths]
            summary_block = _folder_summary_block(n_entries, folders)
            summary = f"Deleted {len(n_deleted)} file(s) ({_bytes_fmt(n_deleted_size)}).\n"
            if n_deleted:
                summary += (f"\nSummary:\n{summary_block}\n\nDetails:\n\nDeleted:\n"
                            + "\n".join(p_ for p_, _ in n_deleted))
            if failed:
                summary += "\n\nFAILED:\n" + "\n".join(failed)
            del_line = (f"Deleted: {len(n_deleted)} file(s) ({_bytes_fmt(n_deleted_size)})"
                        + (f", {len(failed)} could NOT be deleted (will retry next run)"
                           if failed and not is_owner else ""))
            del_attachment = None
            try:
                if is_owner:
                    # the full list: still-due files first, the deleted ones at the end
                    del_attachment = _acq_full_list(
                        folders, final_notice, upcoming, min_notify, cfg.get("system_name", ""),
                        deleted=[(f_, m_, s_) for f_, m_, s_, _d in n_entries])
                    note_t = note_h = ""
                    if del_attachment:
                        note_t = (f"Every deleted file is listed at the end of the attached file "
                                  f"{del_attachment[0]}.")
                        note_h = ('<div style="font-size:12px; color:#6b7280; margin:4px 0 12px;">Every deleted '
                                  f'file is listed at the end of the attached file <b>{del_attachment[0]}</b>.</div>')
                    text_body, html_body = build_owner_notification(
                        f"{_user_greeting(cfg.get('system_name', ''))}\n\n"
                        f"This is a notification that {len(n_deleted)} file(s) "
                        f"({_bytes_fmt(n_deleted_size)}) have been deleted from your folder.",
                        notify_trees, owner_viz_children, owner_viz_depth,
                        system_name=cfg.get("system_name", ""),
                        extra_text=note_t, extra_html=note_h,
                    )
                    notif_path = export_owner_notification_html(
                        entity["name"], "deleted", html_body, dry_run=dry_run
                    )
                    if notif_path:
                        log(f"  Notification HTML exported to {notif_path}")
                else:
                    text_body = f"{ADMIN_GREETING}\n\n{summary}"
                    html_body = None
                _send(
                    f"{subject_prefix} Done — {len(n_deleted)} file(s) deleted",
                    text_body, html_body, del_line,
                    [f"Deleted: {p_}" for p_, _ in n_deleted]
                    + ([] if is_owner else [f"FAILED: {f_}" for f_ in failed]),
                    attachments=[del_attachment] if del_attachment else None,
                )
            except Exception as e:
                _note(del_line, e)
                log(f"  WARNING: failed to send post-deletion email for {entity['name']}: {e}")

        removed_folders = []
        failed_folders = []
        if cfg.get("cleanup_empty_folders", True):
            removed_folders, failed_folders = remove_empty_subfolders(folders, exclude=entity.get("exclude"))
            if removed_folders:
                log(f"  Removed {len(removed_folders)} now-empty subfolder(s):\n"
                    + "\n".join(removed_folders))
            if failed_folders:
                log(f"  WARNING: could not remove {len(failed_folders)} empty subfolder(s) "
                    f"(likely a permissions issue):\n" + "\n".join(failed_folders))
    else:
        removed_folders = []
        failed_folders = []
        pending = [e for e in to_delete if e[2] >= min_notify]
        if pending:
            _note(f"Due for deletion: {len(pending)} file(s) ({_bytes_fmt(sum(e[2] for e in pending))}) "
                  f"already notified — a real run would delete them now (not deleted: dry run)")

    report = {
        "name": entity["name"],
        "due_count": len(to_delete),
        "due_size": due_size,
        "final_notice_count": len(final_notice),
        "final_notice_size": final_notice_size,
        "upcoming_count": len(upcoming),
        "upcoming_size": upcoming_size,
        "deleted_count": len(deleted),
        "deleted_size": sum(s for _, s in deleted),
        "delete_failed_count": len(failed),
        "delete_failed_size": due_size - sum(s for _, s in deleted) if not dry_run else 0,
        "removed_folders_count": len(removed_folders),
        "removed_folders_failed_count": len(failed_folders),
        # same figures, only files >= the notification size limit — for the
        # per-folder tables in the run summary (totals stay complete)
        "table_due_count": sum(1 for e in to_delete if e[2] >= min_notify),
        "table_due_size": sum(e[2] for e in to_delete if e[2] >= min_notify),
        "table_deleted_count": sum(1 for _, s_ in deleted if s_ >= min_notify),
        "table_deleted_size": sum(s_ for _, s_ in deleted if s_ >= min_notify),
        "table_final_notice_count": sum(1 for e in final_notice if e[2] >= min_notify),
        "table_final_notice_size": sum(e[2] for e in final_notice if e[2] >= min_notify),
        "table_upcoming_count": sum(1 for e in upcoming if e[2] >= min_notify),
        "table_upcoming_size": sum(e[2] for e in upcoming if e[2] >= min_notify),
        "owner_email": entity["email"],
        "in_digest": in_digest,
        "unassigned": bool(entity.get("unassigned")),
        "owner_folders": folders,
        "owner_notices": owner_notices,
        "owner_total_size": sum(n.size for n in notify_trees.values()),
        "owner_warning_size": sum(n.warning_size for n in notify_trees.values()),
        "owner_overdue_size": sum(n.overdue_size for n in notify_trees.values()),
        "notify_trees": notify_trees,
    }
    return report, new_state, status_trees, folder_trees, folders


# --------------------------------------------------------------------------
# Processing PC mode: PROJECT<number> folders as retention units
# --------------------------------------------------------------------------

def _fmt_date(d):
    """'1 Oct 2026' — locale-independent (see _deletion_date)."""
    if isinstance(d, datetime):
        d = d.date()
    return f"{d.day} {_MONTH_ABBR[d.month - 1]} {d.year}"


def _fmt_age(days):
    """Human-friendly folder age: '5 days', '3 weeks', '9 weeks (63 days)'."""
    days = max(int(days), 0)
    if days < 14:
        return f"{days} day{'s' if days != 1 else ''}"
    weeks = days // 7
    return f"{weeks} weeks ({days} days)"


def _folder_birth(st):
    """Creation time of a folder, when the OS reports one (Windows, macOS,
    some BSDs). None on Linux, where the tool falls back to the date it first
    saw the folder."""
    bt = getattr(st, "st_birthtime", None)
    if bt:
        return datetime.fromtimestamp(bt)
    if os.name == "nt":
        return datetime.fromtimestamp(st.st_ctime)  # creation time on Windows
    return None


def _walk_project_folder(root):
    """Walks one PROJECT folder. Returns (files, last_change, errors):
    files = [(rel_parts, name, size)], last_change = newest modification
    time of any file OR folder inside (the folder itself included — adding,
    deleting or renaming something changes its parent folder's time), errors
    = number of entries that could not be read. Symlinks are not followed."""
    files = []
    errors = 0
    try:
        last = os.stat(root, follow_symlinks=False).st_mtime
    except OSError:
        return [], None, 1
    stack = [(str(root), ())]
    while stack:
        dir_path, rel = stack.pop()
        try:
            it = os.scandir(dir_path)
        except OSError:
            errors += 1
            continue
        with it:
            for entry in it:
                try:
                    st = entry.stat(follow_symlinks=False)
                except OSError:
                    errors += 1
                    continue
                if st.st_mtime > last:
                    last = st.st_mtime
                if stat_module.S_ISDIR(st.st_mode):
                    stack.append((entry.path, rel + (entry.name,)))
                else:
                    size = st.st_size if stat_module.S_ISREG(st.st_mode) else 0
                    files.append((rel, entry.name, size))
    return files, datetime.fromtimestamp(last), errors


def _item_size(path):
    """Total bytes of a file or folder (for file-issue reports)."""
    try:
        if Path(path).is_dir():
            files, _, _ = _walk_project_folder(path)
            return sum(s for _, _, s in files), len(files)
        return os.stat(path).st_size, 1
    except OSError:
        return 0, 0


def scan_project_owner(folders, cfg, state, now=None):
    """
    Processing PC scan of one owner (PROJECTS/<email>/, possibly several such
    folders on different drives). Every direct subfolder named PROJECT<number>
    (optionally _<name>) is one unit; everything else directly in the owner folder is a "file
    issue" (reported, never deleted). Read-only: returns a dict with the
    classification and the new state records, nothing is changed on disk.

    Retention of a unit: kept until BOTH
        created     + max_age_days             and
        last change + project_extension_days
    have passed. Any change inside the folder therefore pushes its deletion
    date back, and also resets its warnings (they start over). On top of
    that, deletion is never sooner than min_notice_days after the first
    warning (see _apply_min_notice); warnings follow the same one-per-run
    rule as Acquisition PC (see _next_warning).

    A folder that was deleted and later created again under the same name is
    a NEW folder: its identity (device + inode / file id, and its creation
    time where the OS reports one) is stored and compared on every scan.
    """
    now = now or datetime.now()
    max_age = int(cfg.get("max_age_days", 90))
    ext = int(cfg.get("project_extension_days", 42))
    offsets = sorted(set(int(d) for d in cfg.get("warning_offsets_days", [])), reverse=True)
    upcoming_window = max(offsets) if offsets else 0
    min_notify = notify_min_kb(cfg) * 1024

    _excl_by_path = _exclusion_matcher(cfg)[0].by_path
    units, naming, forget = [], [], []
    to_delete, final_notice, upcoming = [], [], []
    warn_buckets = {o: [] for o in offsets}
    new_state = {}
    status_trees, notify_trees, folder_trees = {}, {}, {}
    scan_errors = 0

    for folder in folders:
        folder = str(folder)
        status_trees[folder] = _FolderNode()
        notify_trees[folder] = _FolderNode()
        folder_trees[folder] = _FolderNode()
        root = Path(folder)
        if not root.exists():
            continue
        root_resolved = root.resolve()
        try:
            children = sorted(root.iterdir(), key=lambda p: p.name.lower())
        except OSError:
            scan_errors += 1
            continue
        seen_keys = set()
        for child in children:
            if _excl_by_path(child):
                continue  # an "Excluded folder" (full path): shown separately, never touched
            try:
                is_dir = child.is_dir() and not child.is_symlink()
            except OSError:
                continue
            if not is_dir or not PROJECT_FOLDER_RE.match(child.name):
                if not is_dir and child.name.lower() in NAMING_IGNORED_FILES:
                    continue
                size, count = _item_size(child)
                if not is_dir and size < min_notify:
                    continue  # tiny loose file (system clutter) — not worth a warning
                if is_dir and count == 0:
                    continue  # empty folder (e.g. left over after a deletion) — nothing to move
                naming.append({"path": child, "key": str(root_resolved / child.name),
                               "is_dir": is_dir, "size": size, "count": count})
                _tree_add(status_trees[folder], (child.name,) if is_dir else (), size, count=count)
                if size >= min_notify:
                    _tree_add(notify_trees[folder], (child.name,) if is_dir else (), size, count=count)
                continue

            key = str(root_resolved / child.name)
            seen_keys.add(key)
            try:
                st = os.stat(child, follow_symlinks=False)
            except OSError:
                scan_errors += 1
                continue
            files, last_change, errs = _walk_project_folder(child)
            scan_errors += errs
            if last_change is None:
                continue
            ident = f"{st.st_dev}:{st.st_ino}"
            birth = _folder_birth(st)

            rec = state.get(key)
            if rec and rec.get("kind") != "project":
                rec = None
            if rec and rec.get("ident") and rec["ident"] != ident:
                rec = None  # deleted and re-created since the last scan: a NEW folder
            if rec and birth and rec.get("created_by_os"):
                try:
                    if abs((datetime.fromisoformat(rec["created"]) - birth).total_seconds()) > 5:
                        rec = None
                except (KeyError, ValueError):
                    pass

            if birth:
                created, created_by_os = birth, True
            elif rec and rec.get("created"):
                created, created_by_os = datetime.fromisoformat(rec["created"]), False
            else:
                created, created_by_os = now, False  # Linux: first seen by the tool

            warned = set(rec.get("warned") or []) if rec else set()
            changed = bool(rec) and rec.get("mtime") != last_change.isoformat()
            reset = changed and bool(warned)
            rec_for_notice = rec
            if changed:
                warned = set()  # something changed inside: retention and warnings start over
                rec_for_notice = None

            age_days = (now - created).days
            idle_days = (now - last_change).days
            base_days = max(max_age - age_days, ext - idle_days)
            force_now = bool(cfg.get("_initial_cleanup")) and base_days <= 0  # initial cleanup: delete now
            if force_now:
                days_until, first_notified = base_days, None
            else:
                days_until, first_notified = _apply_min_notice(
                    base_days, rec_for_notice, warned, min_notice_days(cfg), now)
            deletion_date = now.date() + timedelta(days=max(days_until, 1))
            size = sum(s for _, _, s in files)

            unit = {
                "name": child.name, "path": child, "key": key, "owner_folder": folder,
                "size": size, "count": len(files),
                "notify_size": sum(s for _, _, s in files if s >= min_notify),
                "notify_count": sum(1 for _, _, s in files if s >= min_notify),
                "created": created, "created_by_os": created_by_os, "age_days": age_days,
                "last_change": last_change, "idle_days": idle_days,
                "days_until": days_until, "deletion_date": deletion_date,
                "kept_by_activity": age_days >= max_age and base_days > 0 and idle_days < ext,
                "reset": reset, "status": "safe",
                "files": files,  # [(rel_parts, name, size)] — for the full-list attachment
            }

            is_overdue = days_until <= 0
            is_warning = (not is_overdue) and upcoming_window and days_until <= upcoming_window
            if is_overdue:
                if warned or force_now:
                    unit["status"] = "due"
                    to_delete.append(unit)
                else:
                    # only reachable with min_notice_days = 0 (old behavior)
                    unit["status"] = "final"
                    final_notice.append(unit)
                    warned.add(0)
                    first_notified = first_notified or now.isoformat()
            else:
                if is_warning:
                    unit["status"] = "upcoming"
                    upcoming.append(unit)
                o, warned = _next_warning(days_until, warned, offsets)
                if o is not None:
                    warn_buckets[o].append(unit)
                    unit["status"] = "warned"
                    first_notified = first_notified or now.isoformat()
            units.append(unit)

            new_state[key] = {
                "kind": "project", "ident": ident, "created": created.isoformat(),
                "created_by_os": created_by_os, "mtime": last_change.isoformat(),
                "warned": sorted(warned),
            }
            if first_notified and warned:
                new_state[key]["first_notified"] = first_notified
            if rec and rec.get("delete_failed"):
                new_state[key]["delete_failed"] = True

            for rel, _name, fsize in files:
                parts = (child.name,) + tuple(rel)
                red = days_until < DUE_SOON_DAYS  # bars: due in < 1 week, upcoming from the first warning
                ov = fsize if red else 0
                wa = fsize if (not red and upcoming_window and days_until <= upcoming_window) else 0
                _tree_add(status_trees[folder], parts, fsize, overdue=ov, warning=wa)
                if fsize >= min_notify:
                    _tree_add(notify_trees[folder], parts, fsize, overdue=ov, warning=wa)
                if is_overdue:
                    _tree_add(folder_trees[folder], parts, fsize)

        # History of PROJECT folders that no longer exist is forgotten, so a
        # folder created again later with the same name starts from scratch.
        prefix = str(root_resolved) + os.sep
        for k, v in state.items():
            if (isinstance(v, dict) and v.get("kind") in ("project", "naming") and k.startswith(prefix)
                    and os.sep not in k[len(prefix):] and k not in seen_keys
                    and not any(n["key"] == k for n in naming)):
                forget.append(k)

    # file-issue reminders: state keeps when the user was last told
    for n in naming:
        rec = state.get(n["key"])
        last = None
        if isinstance(rec, dict) and rec.get("kind") == "naming" and rec.get("notified"):
            try:
                last = datetime.fromisoformat(rec["notified"])
            except ValueError:
                last = None
        n["last_notified"] = last
        n["due_reminder"] = last is None or (now - last).days >= NAMING_REMINDER_DAYS
        if last:
            new_state[n["key"]] = {"kind": "naming", "notified": last.isoformat()}

    units.sort(key=lambda u: (u["days_until"], _natural_key(u["name"])))
    return {
        "project_scan": True, "units": units, "naming": naming, "forget": forget,
        "to_delete": to_delete, "final_notice": final_notice, "upcoming": upcoming,
        "warn_buckets": warn_buckets, "new_state": new_state,
        "status_trees": status_trees, "notify_trees": notify_trees, "folder_trees": folder_trees,
        "scan_errors": scan_errors,
    }


def _unlink_forced(f):
    """Deletes a file; a read-only file (Windows "Access is denied") gets its
    read-only flag cleared and is tried once more."""
    try:
        Path(f).unlink()
    except PermissionError:
        try:
            os.chmod(f, stat_module.S_IWRITE | stat_module.S_IREAD)
        except OSError:
            raise
        Path(f).unlink()


def _rmtree(path):
    """shutil.rmtree that also removes read-only files (common on Windows).
    Returns a list of 'path -- ERROR' strings for anything left behind."""
    import shutil
    errors = []

    def on_error(func, p, exc_info):
        try:
            os.chmod(p, stat_module.S_IWRITE | stat_module.S_IREAD | stat_module.S_IEXEC)
            func(p)
        except OSError as e:
            errors.append(f"{p} -- ERROR: {e}")

    try:
        if sys.version_info >= (3, 12):
            shutil.rmtree(path, onexc=lambda f, p, e: on_error(f, p, None))
        else:
            shutil.rmtree(path, onerror=on_error)
    except OSError as e:
        errors.append(f"{path} -- ERROR: {e}")
    return errors


def _retention_rule_text(cfg):
    return f"A PROJECT folder is currently kept for at least {int(cfg.get('max_age_days', 90))} days after it was created."


def retention_description(cfg):
    """One-line description of the deletion rule, for summaries/logs."""
    if pc_mode(cfg) == "processing":
        return (f"Processing PC — PROJECT folders kept at least {int(cfg.get('max_age_days', 90))} days after "
                f"creation and {int(cfg.get('project_extension_days', 42))} days after last change")
    return f"Acquisition PC — deletes files older than {int(cfg.get('max_age_days', 42))} days"


def _unit_line(u, dry_run=False):
    """One-line description of a PROJECT folder for text emails / digest."""
    made = "created" if u["created_by_os"] else "first seen"
    return (f"{u['name']}  ({_bytes_fmt(u['size'])}, {_fmt_age(u['age_days'])} old — {made} "
            f"{_fmt_date(u['created'])}, last change {_fmt_date(u['last_change'])})")


_STATUS_STYLE = {
    "deleted": ("Deleted", "#2e8b57"),
    "due": ("Deletion due", "#c0392b"),
    "final": ("Final notice", "#c0392b"),
    "warned": ("Warning", "#d9822b"),
    "upcoming": ("Upcoming", "#d9822b"),
    "safe": ("Kept", "#6b7280"),
    "failed": ("Could not delete", "#c0392b"),
    "kept_changed": ("Kept — changed", "#2e8b57"),
}


# --- Acquisition PC: "Your folders" table + the full list attached to the email ---
ACQ_TABLE_MAX_ROWS = 100      # folder lines in the email; the rest is in the attachment
FULL_LIST_MAX_ROWS = 20000    # file lines in the attachment (keeps the email well under 10 MB)
_LOOSE_LABEL = "(files directly in your folder)"


def _short_name(path, limit=60):
    """Display version of a long file or folder path for the email tables.
    The file name matters most (its end usually holds the numbering, e.g.
    _z007 or T0012, and the extension), so: 'first/…/name' if that fits,
    else '…/name', else the name cut in the middle with its end kept.
    The full path is always in the attached list."""
    p = str(path).replace("\\", "/")
    if len(p) <= limit:
        return p
    parts = [x for x in p.split("/") if x]
    name = parts[-1] if parts else p
    prefix = ""
    if len(parts) > 1:
        cand = f"{parts[0]}/…/{name}" if len(parts) > 2 else p
        if len(cand) <= limit:
            return cand
        prefix = "…/"
        if len(prefix) + len(name) <= limit:
            return prefix + name
    room = max(10, limit - len(prefix) - 1)
    keep_end = max(8, round(room * 0.6))
    keep_start = max(4, room - keep_end)
    return prefix + name[:keep_start] + "…" + name[-keep_end:]


def _short_root(path, limit=70):
    """A long user-folder path, shortened from the left so the end stays
    visible: '…/PROJECTS/anna.muster@tu-dresden.de'."""
    p = str(path)
    if len(p) <= limit:
        return p
    sep = "\\" if "\\" in p else "/"
    parts = [x for x in p.split(sep) if x]
    out = parts[-1]
    for part in reversed(parts[:-1]):
        if len(out) + len(part) + 3 > limit:
            break
        out = part + sep + out
    return "…" + sep + out


def _natural_key(name):
    """Sort key so PROJECT2 comes before PROJECT10 (case-insensitive)."""
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", str(name))]


def _rel_to_roots(path, folders):
    """(root, relative parts) of a file inside one of the user's folders."""
    p = str(path)
    for root in folders:
        for r in (str(root), os.path.realpath(str(root))):
            rel = os.path.relpath(p, r)
            if not rel.startswith(".."):
                return root, Path(rel).parts
    return folders[0] if folders else "", Path(p).parts[-1:]


def _acq_entries(final_notice, upcoming, min_notify):
    """Files the user should know about: final notice + upcoming (incl. warned),
    only those >= the notification size limit. (path, mtime, size, days, status)"""
    out = [(f, m, s, d, "final") for f, m, s, d in final_notice if s >= min_notify]
    out += [(f, m, s, d, "upcoming") for f, m, s, d in upcoming if s >= min_notify]
    return out


def _acq_group(entries, folders):
    """Groups entries by first-level folder inside the user folder."""
    groups = {}
    for f, m, s, d, st in entries:
        root, parts = _rel_to_roots(f, folders)
        label = parts[0] if len(parts) > 1 else _LOOSE_LABEL
        if len(folders) > 1:
            label = f"{label}  ({root})"
        g = groups.setdefault(label, {"label": label, "root": root, "first": parts[0] if len(parts) > 1 else None,
                                      "size": 0, "count": 0, "min_d": d, "max_d": d, "final": False, "files": [],
                                      "last": m})
        g["last"] = max(g["last"], m)
        g["size"] += s
        g["count"] += 1
        g["min_d"] = min(g["min_d"], d)
        g["max_d"] = max(g["max_d"], d)
        g["final"] = g["final"] or st == "final"
        g["files"].append((parts, m, s, d, st))
    rows = sorted(groups.values(), key=lambda g: (g["min_d"], -g["size"]))
    return rows


def _date_range(min_d, max_d):
    """'30 Nov 2026 (in 27 days)', or a compact range: '4–6 Nov 2026 (in 1–3 days)',
    '28 Nov – 2 Dec 2026 (in 25–29 days)'."""
    today = datetime.now().date()
    na, nb = max(min_d, 1), max(max_d, 1)
    a, b = today + timedelta(days=na), today + timedelta(days=nb)
    if a == b:
        return f"{_fmt_date(a)} ({_days_left_text(a)})"
    if (a.year, a.month) == (b.year, b.month):
        span = f"{a.day}–{b.day} {_MONTH_ABBR[b.month - 1]} {b.year}"
    elif a.year == b.year:
        span = f"{a.day} {_MONTH_ABBR[a.month - 1]} – {b.day} {_MONTH_ABBR[b.month - 1]} {b.year}"
    else:
        span = f"{_fmt_date(a)} – {_fmt_date(b)}"
    return f"{span} (in {na}–{nb} days)"


ACQ_FILES_PER_FOLDER = 5     # biggest due/upcoming files shown under each folder


def _bar_html(size, overdue, warning, global_max, width=90):
    """Small current/upcoming/overdue bar, the same look as the folder overview."""
    _used, safe_f, warn_f, over_f = _viz_size_split(size, overdue, warning, global_max)
    safe_pct, warn_pct, over_pct = round(safe_f * 100), round(warn_f * 100), round(over_f * 100)
    empty_pct = max(0, 100 - safe_pct - warn_pct - over_pct)
    cells = "".join(
        f'<td width="{pct}%" bgcolor="{color}" style="background-color:{color}; font-size:1px; '
        f'line-height:10px;">&nbsp;</td>'
        for pct, color in ((safe_pct, "#4fd67a"), (warn_pct, "#f0a63a"), (over_pct, "#e0554f"),
                           (empty_pct, "#e8e8ea")) if pct > 0)
    return (f'<table role="presentation" width="{width}" cellpadding="0" cellspacing="0" '
            f'style="width:{width}px; border-collapse:collapse;"><tr>{cells}</tr></table>')


def _acq_folder_table(folders, final_notice, upcoming, notify_trees, min_notify, attachment_name=None):
    """(text, html) for Acquisition PC owner emails — ONE combined overview:
    the user folder, then every first-level folder with data due (most urgent
    first; bar = current/upcoming/overdue share), each followed by its
    ACQ_FILES_PER_FOLDER biggest due/upcoming files; one line for the folders
    with nothing due. Capped at ACQ_TABLE_MAX_ROWS folders (the rest: attachment).
    Replaces the separate bar overview in these emails, so nothing is listed twice."""
    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    rows = _acq_group(_acq_entries(final_notice, upcoming, min_notify), folders)
    if not rows:
        return "", ""
    listed = {(g["root"], g["first"]) for g in rows}
    calm_n = calm_size = 0
    nodes = {}
    for root in folders:
        node = notify_trees.get(root)
        if not node:
            continue
        for name, child in node.children.items():
            nodes[(root, name)] = child
            if (root, name) not in listed:
                calm_n += 1
                calm_size += child.size
    shown, rest = rows[:ACQ_TABLE_MAX_ROWS], rows[ACQ_TABLE_MAX_ROWS:]
    folder_max = max([n.size for n in nodes.values()] + [g["size"] for g in rows] + [2])

    cell = "padding:4px 8px; vertical-align:middle;"
    th = ('style="padding:5px 8px; font-size:11px; color:#6b7280; text-transform:uppercase; '
          'font-weight:normal; border-bottom:1px solid #e5e7eb; text-align:left;"')
    trs, text = [], ["Your folders with data due for deletion (most urgent first; biggest files listed):"]

    # the user folder itself
    for root in folders:
        node = notify_trees.get(root)
        if not node:
            continue
        trs.append(
            '<tr style="background:#f3f4f6;">'
            f'<td style="{cell}">{_bar_html(node.size, node.overdue_size, node.warning_size, node.size)}</td>'
            f'<td style="{cell} font-weight:bold; {_PATH_WRAP_CSS}">{_path_html(_short_root(root, 70))}</td>'
            f'<td style="{cell} text-align:right; white-space:nowrap;">{node.count:,}</td>'
            f'<td style="{cell} text-align:right; white-space:nowrap;">{esc(_bytes_fmt(node.size))}</td>'
            f'<td style="{cell} font-size:12px; color:#6b7280;" colspan="2">'
            f'{esc(_bytes_fmt(node.overdue_size + node.warning_size))} due or upcoming</td></tr>')
        text.append(f"  {root}: {node.count:,} file(s), {_bytes_fmt(node.size)} "
                    f"({_bytes_fmt(node.overdue_size + node.warning_size)} due or upcoming)")

    for g in shown:
        node = nodes.get((g["root"], g["first"]))
        when = _date_range(g["min_d"], g["max_d"])
        label, color = (("Final notice", "#c0392b") if g["final"] else band_status(g["min_d"]))
        if node is not None:
            bar = _bar_html(node.size, node.overdue_size, node.warning_size, folder_max)
            f_count, f_size = node.count, node.size
        else:  # loose files directly in the user folder
            bar = _bar_html(g["size"], 0, g["size"], folder_max)
            f_count, f_size = g["count"], g["size"]
        due_note = ("" if g["size"] >= f_size else
                    f'<div style="font-size:11px; color:#6b7280; font-weight:normal;">'
                    f'{g["count"]:,} file(s), {esc(_bytes_fmt(g["size"]))} due</div>')
        trs.append(
            '<tr style="border-top:1px solid #e5e7eb;">'
            f'<td style="{cell}">{bar}</td>'
            f'<td style="{cell} font-weight:bold; {_PATH_WRAP_CSS}">{esc(_short_name(g["label"], 45))}{due_note}</td>'
            f'<td style="{cell} text-align:right; white-space:nowrap;">{f_count:,}</td>'
            f'<td style="{cell} text-align:right; white-space:nowrap;">{esc(_bytes_fmt(f_size))}</td>'
            f'<td style="{cell} white-space:nowrap;">{esc(_fmt_date(g["last"]))}</td>'
            f'<td style="{cell} white-space:nowrap;">{esc(when)}'
            f'<div style="font-size:11px; font-weight:bold; color:{color};">{label}</div></td></tr>')
        text.append(f"  {g['label']}: {g['count']:,} of {f_count:,} file(s) due ({_bytes_fmt(g['size'])}), "
                    f"last change {_fmt_date(g['last'])}, deletion: {when}  [{label}]")
        files = sorted(g["files"], key=lambda e: -e[2])
        for parts, m, sz, d, _st in files[:ACQ_FILES_PER_FOLDER]:
            name = os.path.join(*parts[1:]) if len(parts) > 1 else parts[0]
            trs.append(
                '<tr>'
                f'<td style="{cell}"></td>'
                f'<td style="{cell} padding-left:22px; font-size:12px; color:#444; word-break:break-all;">'
                f'{esc(_short_name(name, 55))}</td>'
                f'<td style="{cell}"></td>'
                f'<td style="{cell} text-align:right; white-space:nowrap; font-size:12px; color:#444;">'
                f'{esc(_bytes_fmt(sz))}</td>'
                f'<td style="{cell} white-space:nowrap; font-size:12px; color:#444;">{esc(_fmt_date(m))}</td>'
                f'<td style="{cell} white-space:nowrap; font-size:12px; color:#444;">{esc(_date_range(d, d))}</td>'
                '</tr>')
            text.append(f"      {name}  {_bytes_fmt(sz)}, deletion {_date_range(d, d)}")
        if len(files) > ACQ_FILES_PER_FOLDER:
            more = files[ACQ_FILES_PER_FOLDER:]
            line = (f"… and {len(more):,} more due file(s) in this folder "
                    f"({_bytes_fmt(sum(e[2] for e in more))})")
            trs.append(f'<tr><td></td><td colspan="5" style="padding:0 8px 6px 22px; font-size:11px; '
                       f'color:#999;">{esc(line)}</td></tr>')
            text.append(f"      {line}")

    notes = []
    if rest:
        notes.append(f"… and {len(rest)} more folder(s) with data due "
                     f"({_bytes_fmt(sum(g['size'] for g in rest))}, {sum(g['count'] for g in rest):,} file(s))")
    if calm_n:
        notes.append(f"… plus {calm_n} folder(s) with nothing due ({_bytes_fmt(calm_size)})")
    if attachment_name:
        notes.append(f"Every file, with its deletion date, is listed in the attached file {attachment_name}.")
    text.extend(f"  {n}" for n in notes)
    legend = (
        '<div style="font-family:Arial,sans-serif; font-size:12px; color:#555; margin:2px 0 6px;">'
        '<span style="display:inline-block;width:9px;height:9px;background-color:#4fd67a;'
        'margin-right:4px;">&nbsp;</span>Not scheduled for deletion&nbsp;&nbsp;'
        '<span style="display:inline-block;width:9px;height:9px;background-color:#f0a63a;'
        'margin-right:4px;">&nbsp;</span>' + upcoming_label(True) + '&nbsp;&nbsp;'
        '<span style="display:inline-block;width:9px;height:9px;background-color:#e0554f;'
        'margin-right:4px;">&nbsp;</span>' + due_label(True) + '</div>')
    html = (
        '<div style="font-size:13px; font-weight:bold; margin:14px 0 4px;">'
        'Your folders with data due for deletion</div>' + legend
        + '<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
        'style="border-collapse:collapse; font-size:13px; border:1px solid #e5e7eb; margin:0 0 6px;">'
        f'<tr><th {th}></th><th {th}>Folder / biggest files</th><th {th} style="text-align:right;">Files</th>'
        f'<th {th} style="text-align:right;">Size</th><th {th}>Last change</th><th {th}>Deletion</th></tr>'
        + "".join(trs) + "</table>"
        + "".join(f'<div style="font-size:12px; color:#6b7280; margin:2px 0;">{esc(n)}</div>' for n in notes)
        + '<div style="margin:0 0 14px;"></div>'
    )
    return "\n".join(text), html


def _full_list_filename(system_name):
    stamp = datetime.now().strftime("%Y-%m-%d")
    sysp = _sanitize_filename_part(system_name) + "_" if system_name else ""
    return f"PoL_Data_Storage_{sysp}full_list_{stamp}.html"


def _full_list_html(title, intro, columns, sections):
    """Standalone HTML page (the attachment): one table per section.
    sections: [(heading, rows)], rows = lists of cell strings. Capped at
    FULL_LIST_MAX_ROWS rows in total."""
    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    left = FULL_LIST_MAX_ROWS
    total = sum(len(r) for _, r in sections)
    parts = [
        '<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8">'
        '<meta name="viewport" content="width=device-width,initial-scale=1">'
        f"<title>{esc(title)}</title><style>"
        "body{font-family:Arial,Helvetica,sans-serif;font-size:13px;color:#222;margin:24px;}"
        "h1{font-size:18px;margin:0 0 4px}h2{font-size:14px;margin:22px 0 6px}"
        "p{color:#555;margin:2px 0}table{border-collapse:collapse;width:100%;margin-top:4px}"
        "th{font-size:11px;text-transform:uppercase;color:#6b7280;font-weight:normal;text-align:left;"
        "border-bottom:1px solid #ddd;padding:5px 8px}"
        "td{padding:4px 8px;border-bottom:1px solid #f0f0f0;vertical-align:top}"
        "td.n{text-align:right;white-space:nowrap}td.p{word-break:break-all}"
        ".final{color:#c0392b;font-weight:bold}.upcoming{color:#d9822b;font-weight:bold}"
        ".deleted{color:#6b7280;font-weight:bold}h2.del{color:#6b7280;border-top:2px solid #ddd;padding-top:14px}"
        ".issue{color:#d9822b;font-weight:bold}"
        "</style></head><body>",
        f"<h1>{esc(title)}</h1>",
    ]
    parts += [f"<p>{esc(line)}</p>" for line in intro]
    for heading, rows in sections:
        if not rows or left <= 0:
            continue
        hcls = ' class="del"' if heading.startswith("Deleted") else ""
        parts.append(f"<h2{hcls}>{esc(heading)}</h2><table><tr>"
                     + "".join(f"<th>{esc(c)}</th>" for c in columns) + "</tr>")
        for row in rows[:left]:
            cls = {"Final notice": "final", "Deletion due": "final", "Due": "final", "Upcoming": "upcoming",
                   "Deleted": "deleted",
                   "Warning": "upcoming", "File issue": "issue"}.get(row[-1], "")
            cells = []
            for i, c in enumerate(row):
                kind = "n" if columns[i] in ("Size", "Files") else ("p" if i == 0 else "")
                if i == len(row) - 1 and cls:
                    kind = cls
                cells.append(f'<td class="{kind}">{esc(c)}</td>' if kind else f"<td>{esc(c)}</td>")
            parts.append("<tr>" + "".join(cells) + "</tr>")
        parts.append("</table>")
        left -= len(rows)
    if total > FULL_LIST_MAX_ROWS:
        parts.append(f"<p><b>… and {total - FULL_LIST_MAX_ROWS:,} more file(s) not listed here.</b></p>")
    parts.append(f"<p style='margin-top:18px;font-size:11px;color:#999'>Generated "
                 f"{datetime.now():%d %b %Y, %H:%M} by PoL Data Storage. Questions: pol_microscopy@tu-dresden.de</p>"
                 "</body></html>")
    return "".join(parts).encode("utf-8")


def _acq_full_list(folders, final_notice, upcoming, min_notify, system_name, deleted=None):
    """(filename, bytes) or None: every due/upcoming file of an Acquisition PC
    user, most urgent first — and, at the end, the files deleted in this run.
    deleted: [(path, mtime, size)]."""
    rows = _acq_group(_acq_entries(final_notice, upcoming, min_notify), folders)
    deleted = [e for e in (deleted or []) if e[2] >= min_notify]
    if not rows and not deleted:
        return None
    sections = []
    for g in rows:
        files = sorted(g["files"], key=lambda e: (e[3], str(e[0])))
        sections.append((
            f"{g['label']} — {g['count']:,} file(s), {_bytes_fmt(g['size'])}",
            [[os.path.join(*parts), _bytes_fmt(s), _fmt_date(m), _date_range(d, d),
              "Final notice" if st == "final" else band_status(d)[0]] for parts, m, s, d, st in files],
        ))
    today = _fmt_date(datetime.now())
    if deleted:
        groups = {}
        for f, m, sz in deleted:
            root, parts = _rel_to_roots(f, folders)
            label = parts[0] if len(parts) > 1 else _LOOSE_LABEL
            groups.setdefault(label, []).append((parts, m, sz))
        for label in sorted(groups, key=_natural_key):
            fl = sorted(groups[label], key=lambda e: e[0])
            sections.append((
                f"Deleted on {today} — {label} — {len(fl):,} file(s), {_bytes_fmt(sum(e[2] for e in fl))}",
                [[os.path.join(*parts), _bytes_fmt(sz), _fmt_date(m), f"deleted {today}", "Deleted"]
                 for parts, m, sz in fl],
            ))
    n = sum(g["count"] for g in rows)
    intro = []
    if rows:
        intro.append(f"{n:,} file(s), {_bytes_fmt(sum(g['size'] for g in rows))}, due for deletion in: "
                     + ", ".join(map(str, folders)))
        intro.append("Most urgent folders first. Move anything you want to keep before its deletion date.")
    if deleted:
        intro.append(f"At the end: the {len(deleted):,} file(s) ({_bytes_fmt(sum(e[2] for e in deleted))}) "
                     f"deleted on {today}.")
    name = _full_list_filename(system_name)
    data = _full_list_html(
        "Your files due for deletion" if rows else "Your deleted files",
        intro, ["Path", "Size", "Last modified", "Deletion", "Status"], sections,
    )
    return name, data


def _proc_full_list(units, naming, folders, min_notify, system_name):
    """(filename, bytes) or None: Processing PC — every file in the user's PROJECT
    folders that are due or upcoming, plus the items with a file issue."""
    def status_of(u):
        st = "due" if u["status"] == "failed" else u["status"]
        return {"final": "Final notice", "due": "Deletion due", "warned": "Warning",
                "upcoming": "Upcoming"}.get(st)
    shown = [u for u in units if status_of(u)]
    gone = [u for u in units if u["status"] == "deleted"]
    if not shown and not naming and not gone:
        return None
    shown.sort(key=lambda u: (u["days_until"], _natural_key(u["name"])))
    sections = []
    for u in shown:
        label = status_of(u)
        if label in ("Warning", "Upcoming"):
            label = band_status(u["days_until"])[0]  # same words/colours as the email
        when = (f"{_deletion_date(0)} (tomorrow)" if u["days_until"] <= 0
                else f"{_fmt_date(u['deletion_date'])} ({_days_left_text(u['deletion_date'])})")
        files = sorted((f for f in u.get("files", []) if f[2] >= min_notify), key=lambda f: (f[0], f[1]))
        sections.append((
            f"{u['name']} — will be deleted on {when}; {len(files):,} file(s), "
            f"{_bytes_fmt(sum(f[2] for f in files))}",
            [[os.path.join(u["name"], *rel, name), _bytes_fmt(size), when, label] for rel, name, size in files],
        ))
    if naming:
        sections.append((
            "Not inside a PROJECT folder (please move into a PROJECT folder)",
            [[str(n["path"]), _bytes_fmt(n["size"]), "\u2014", "File issue"]
             for n in sorted(naming, key=lambda n: _natural_key(n["path"]))],
        ))
    today = _fmt_date(datetime.now())
    for u in sorted(gone, key=lambda u: _natural_key(u["name"])):
        files = sorted((f for f in u.get("files", []) if f[2] >= min_notify), key=lambda f: (f[0], f[1]))
        sections.append((
            f"Deleted on {today} — {u['name']} — {len(files):,} file(s), "
            f"{_bytes_fmt(sum(f[2] for f in files))}",
            [[os.path.join(u["name"], *rel, name), _bytes_fmt(size), f"deleted {today}", "Deleted"]
             for rel, name, size in files],
        ))
    name = _full_list_filename(system_name)
    data = _full_list_html(
        "Your PROJECT folders due for deletion" if (shown or naming) else "Your deleted PROJECT folders",
        ["In: " + ", ".join(map(str, folders)),
         "PROJECT folders are deleted as a whole. Move anything you want to keep before the deletion date."],
        ["Path", "Size", "Deletion", "Status"],
        sections,
    )
    return name, data


NAMING_LIST_MAX = 5  # file-issue items listed in an email (all of them are in the attachment / log)


def _naming_box(naming, folders=None, attachment_name=None, limit=NAMING_LIST_MAX):
    """(text, html) orange 'File issue(s)' box: at most `limit` items, naturally
    sorted. With `folders` (user emails), items are shown relative to the user
    folder and shortened; the admin sees full paths."""
    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    if any(n.get("level") == "projects" for n in naming):
        body = ("The following item(s) directly inside a PROJECTS folder are not user folders named "
                "like an email address (e.g. anna.muster@tu-dresden.de). They are NOT managed by the "
                "automatic cleanup. Please rename them or move them into the right user folder:")
    else:
        body = ("The following item(s) do not follow the required PROJECT structure or are located outside "
                "of a PROJECT folder (e.g. PROJECT1, PROJECT2, ...):")
    items = sorted(naming, key=lambda n: _natural_key(n["path"]))
    shown, rest = items[:limit], items[limit:]

    def label(n):
        if folders:
            _root, parts = _rel_to_roots(n["path"], folders)
            return _short_name("/".join(parts), 60)
        return str(n["path"])

    text = ["File issue(s): " + body]
    for n in shown:
        text.append(f"  {label(n)}  ({'folder' if n['is_dir'] else 'file'}, {_bytes_fmt(n['size'])})")
    more = ""
    if rest:
        more = (f"\u2026 and {len(rest)} more item(s) ({_bytes_fmt(sum(n['size'] for n in rest))})"
                + (f" \u2014 all are listed in the attached file {attachment_name}" if attachment_name else ""))
        text.append(f"  {more}")
    lines = [
        (esc(label(n)) if folders else _path_html(label(n)))
        + f' <span style="color:#6b7280;">({"folder" if n["is_dir"] else "file"}, {esc(_bytes_fmt(n["size"]))})</span>'
        for n in shown
    ]
    if more:
        lines.append(f'<span style="color:#6b7280; font-family:Arial,sans-serif;">{esc(more)}</span>')
    html = (
        '<div style="margin:6px 0 12px; padding:10px 12px; background:#fdf1e6; border-left:4px solid #d9822b; '
        'border-radius:4px; font-size:13px;">'
        f'<b>File issue(s)</b><br>{esc(body)}'
        '<div style="margin-top:6px; font-family:Consolas,Menlo,monospace; font-size:12px; '
        + _PATH_WRAP_CSS + '">' + "<br>".join(lines) + "</div></div>"
    )
    return "\n".join(text), html


def _project_table(units, naming, cfg, for_user=False, trees=None, folders=None, min_notify=0,
                   include_naming=True):
    """(text, html) table of a user's PROJECT folders (age, last change, size,
    deletion date) plus the list of file issues. for_user: failed deletions
    are an admin matter — users just see such a folder as due. trees (user
    emails): the table is combined with the current/upcoming/overdue bars —
    a row for the user folder, a bar per PROJECT folder and, under each one
    that is due or upcoming, its biggest files — replacing the separate overview."""
    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    text, html = [], []
    if units:
        text.append("Your PROJECT folders:")
        th = ('style="padding:5px 8px; font-size:11px; color:#6b7280; text-transform:uppercase; '
              'font-weight:normal; border-bottom:1px solid #e5e7eb; text-align:left;"')
        rows = []
        combined = trees is not None
        cell = "padding:5px 8px; vertical-align:middle;"
        folder_max = 2
        if combined:
            for root in folders or []:
                node = trees.get(root)
                if node:
                    folder_max = max([folder_max] + [c.size for c in node.children.values()])
            for root in folders or []:
                node = trees.get(root)
                if not node:
                    continue
                rows.append(
                    '<tr style="background:#f3f4f6;">'
                    f'<td style="{cell}">{_bar_html(node.size, node.overdue_size, node.warning_size, node.size)}</td>'
                    f'<td style="{cell} font-weight:bold; {_PATH_WRAP_CSS}" colspan="2">'
                    f'{_path_html(_short_root(root, 70))}</td>'
                    f'<td style="{cell} font-size:12px; color:#6b7280;">{node.count:,} file(s)</td>'
                    f'<td style="{cell} white-space:nowrap; text-align:right;">{esc(_bytes_fmt(node.size))}</td>'
                    f'<td style="{cell} font-size:12px; color:#6b7280;">'
                    f'{esc(_bytes_fmt(node.overdue_size + node.warning_size))} due or upcoming</td></tr>')
        for i, u in enumerate(units):
            status = "due" if (for_user and u["status"] == "failed") else u["status"]
            label, color = _STATUS_STYLE.get(status, ("", "#6b7280"))
            if for_user and status in ("warned", "upcoming"):
                label, color = band_status(u["days_until"])  # same colours as the bars
            if status in ("deleted",):
                when = "deleted"
            elif status == "failed":
                when = "retry next run"
            elif u["days_until"] <= 0:
                when = f"{_deletion_date(0)} (tomorrow)"
            else:
                when = f"{_fmt_date(u['deletion_date'])} ({_days_left_text(u['deletion_date'])})"
            made = "" if u["created_by_os"] else " (first seen)"
            note = " — older than the retention period, kept because files changed recently" \
                if u.get("kept_by_activity") else ""
            text.append(f"  {u['name']:<12} age {_fmt_age(u['age_days'])}{made}, last change "
                        f"{_fmt_date(u['last_change'])}, {_bytes_fmt(u['size'])}, deletion: {when}"
                        f"  [{label}]{note}")
            bg = "#fafafa" if i % 2 else "#ffffff"
            age_html = esc(_fmt_age(u["age_days"])) + (
                '<br><span style="font-size:11px; color:#2e8b57;">kept: recent changes</span>'
                if u.get("kept_by_activity") else "")
            bar_td = ""
            if combined:
                root_node = trees.get(u.get("owner_folder"))
                node = root_node.children.get(u["name"]) if root_node else None
                bar_td = (f'<td style="{cell}">'
                          + (_bar_html(node.size, node.overdue_size, node.warning_size, folder_max) if node else "")
                          + "</td>")
                bg = "#ffffff"
            rows.append(
                f'<tr style="background:{bg};{" border-top:1px solid #e5e7eb;" if combined else ""}">'
                + bar_td +
                f'<td style="padding:5px 8px; font-weight:bold;">{esc(_short_name(u["name"], 40))}</td>'
                f'<td style="padding:5px 8px;">{age_html}'
                f'<div style="font-size:11px; color:#6b7280;">{"created" if u["created_by_os"] else "first seen"} '
                f'{esc(_fmt_date(u["created"]))}</div></td>'
                f'<td style="padding:5px 8px; white-space:nowrap;">{esc(_fmt_date(u["last_change"]))}</td>'
                f'<td style="padding:5px 8px; white-space:nowrap; text-align:right;">{esc(_bytes_fmt(u["size"]))}</td>'
                f'<td style="padding:5px 8px; white-space:nowrap;">{esc(when)}'
                f'<div style="font-size:11px; font-weight:bold; color:{color};">{esc(label)}</div></td>'
                "</tr>"
            )
            if combined and status in ("warned", "final", "upcoming", "due"):
                files = sorted((f for f in u.get("files", []) if f[2] >= min_notify), key=lambda f: -f[2])
                for rel, fname, fsize in files[:ACQ_FILES_PER_FOLDER]:
                    shown_name = _short_name("/".join(tuple(rel) + (fname,)), 55)
                    rows.append(
                        f'<tr><td style="{cell}"></td>'
                        f'<td colspan="3" style="{cell} padding-left:22px; font-size:12px; color:#444; '
                        f'word-break:break-all;">{esc(shown_name)}</td>'
                        f'<td style="{cell} text-align:right; white-space:nowrap; font-size:12px; color:#444;">'
                        f'{esc(_bytes_fmt(fsize))}</td><td></td></tr>')
                if len(files) > ACQ_FILES_PER_FOLDER:
                    more = files[ACQ_FILES_PER_FOLDER:]
                    rows.append(f'<tr><td></td><td colspan="5" style="padding:0 8px 6px 22px; font-size:11px; '
                                f'color:#999;">… and {len(more):,} more file(s) in this folder '
                                f'({esc(_bytes_fmt(sum(f[2] for f in more)))})</td></tr>')
        legend = ""
        if combined:
            legend = (
                '<div style="font-family:Arial,sans-serif; font-size:12px; color:#555; margin:2px 0 6px;">'
                '<span style="display:inline-block;width:9px;height:9px;background-color:#4fd67a;'
                'margin-right:4px;">&nbsp;</span>Not scheduled for deletion&nbsp;&nbsp;'
                '<span style="display:inline-block;width:9px;height:9px;background-color:#f0a63a;'
                'margin-right:4px;">&nbsp;</span>' + upcoming_label(True) + '&nbsp;&nbsp;'
                '<span style="display:inline-block;width:9px;height:9px;background-color:#e0554f;'
                'margin-right:4px;">&nbsp;</span>' + due_label(True) + '</div>')
        html.append(
            '<div style="font-size:13px; font-weight:bold; margin:14px 0 4px;">Your PROJECT folders</div>'
            + legend +
            '<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
            'style="border-collapse:collapse; font-size:13px; border:1px solid #e5e7eb; margin:0 0 12px;">'
            + (f'<tr><th {th}></th><th {th}>Folder / biggest files</th>' if combined else f'<tr><th {th}>Folder</th>')
            + f'<th {th}>Age</th><th {th}>Last change</th>'
            f'<th {th} style="text-align:right;">Size</th><th {th}>Deletion</th></tr>'
            + "".join(rows) + "</table>"
        )
    if naming and include_naming:
        b_text, b_html = _naming_box(naming)
        text.append("")
        text.append(b_text)
        html.append(b_html)
    return "\n".join(text), "".join(html)


def process_project_entity(entity, cfg, state, log, dry_run, send_emails, label_as_test=True,
                           results_log=None, split_results=False, scan_result=None, now=None):
    """
    Processing PC counterpart of process_entity for one PROJECTS owner:
    notifies (one combined email per run), deletes whole PROJECT folders that
    are overdue AND were notified before, and reports file issues.
    Returns the same (report, new_state, status_trees, folder_trees, folders)
    tuple as process_entity. File counts in the report are the files inside
    the affected folders, so the run summary's figures stay "file(s)".
    """
    results_log = results_log or log
    now = now or datetime.now()
    folders = [str(f) for f in entity["folders"]]
    sc = scan_result or scan_project_owner(folders, cfg, state, now)
    units, naming = sc["units"], sc["naming"]
    new_state = dict(sc["new_state"])
    for k in sc["forget"]:
        new_state[k] = None
    status_trees, notify_trees, folder_trees = sc["status_trees"], sc["notify_trees"], sc["folder_trees"]
    system_name = cfg.get("system_name", "")
    subject_prefix = _subject_tag("[Cleanup TEST]" if (dry_run and label_as_test) else "[Cleanup]", system_name)

    warned_units = [u for o in sorted(sc["warn_buckets"], reverse=True) for u in sc["warn_buckets"][o]]
    final_units = sc["final_notice"]
    due_units = sc["to_delete"]
    reset_units = [u for u in units if u["reset"]]
    persist = (not dry_run) or (send_emails and not label_as_test)

    if due_units or final_units or warned_units or naming or reset_units:
        log(f"--- {entity['name']} ({', '.join(folders)}) [Processing PC] ---")
    for u in reset_units:
        log(f"  {u['name']}: files changed since the last warning — retention restarted "
            f"(age {_fmt_age(u['age_days'])}, new deletion date {_fmt_date(u['deletion_date'])})")
    for n in naming:
        log(f"  FILE ISSUE: {n['path']} ({'folder' if n['is_dir'] else 'file'}, "
            f"{_bytes_fmt(n['size'])}) — not a PROJECT<number> folder; left untouched")
    for u in final_units:
        log(f"  {u['name']}: past its retention with no prior warning — final notice, NOT deleting this run "
            f"({_bytes_fmt(u['size'])}, age {_fmt_age(u['age_days'])})")
    for u in warned_units:
        log(f"  {u['name']}: warning — deletion on {_fmt_date(u['deletion_date'])} "
            f"({_bytes_fmt(u['size'])}, age {_fmt_age(u['age_days'])})")

    if due_units or final_units:
        breakdown = build_folder_breakdown_text(
            folder_trees, folders, max_children=int(cfg.get("folder_tree_max_children", 5)),
            max_depth=int(cfg.get("folder_tree_max_depth", 3)),
        )
        if breakdown:
            header = f"--- {entity['name']} ---\n" if split_results else ""
            results_log(f"{header}Folder breakdown (PROJECT folders past their retention):\n" + breakdown)

    # --- deletion (whole folders)
    deleted, failed, skipped_changed = [], [], []
    if due_units:
        log(f"  {len(due_units)} PROJECT folder(s) due for deletion: "
            + ", ".join(f"{u['name']} ({_bytes_fmt(u['size'])})" for u in due_units))
    if not dry_run:
        for u in due_units:
            # re-check right before deleting: if anything changed since the scan, keep it
            _files, latest, _e = _walk_project_folder(u["path"])
            if latest is None:
                new_state[u["key"]] = None
                continue
            if latest > u["last_change"]:
                skipped_changed.append(u)
                u["status"] = "kept_changed"
                log(f"  {u['name']}: changed during this run — NOT deleted, retention restarted")
                continue
            errs = _rmtree(u["path"])
            if errs or u["path"].exists():
                u["status"] = "failed"
                failed.append(u)
                log(f"  FAILED to delete {u['path']} completely:\n    " + "\n    ".join(errs[:20]))
                # keep the warnings; record the folder's time AFTER the partial deletion so
                # the next run doesn't mistake our own deletions for user activity
                _f2, after, _e2 = _walk_project_folder(u["path"])
                rec = dict(new_state.get(u["key"]) or {})
                rec.update({"kind": "project", "delete_failed": True,
                            "mtime": (after or u["last_change"]).isoformat()})
                new_state[u["key"]] = rec
            else:
                u["status"] = "deleted"
                deleted.append(u)
                new_state[u["key"]] = None
                log(f"  Deleted PROJECT folder {u['path']} ({_bytes_fmt(u['size'])}, {u['count']} file(s), "
                    f"age {_fmt_age(u['age_days'])})")
        for u in deleted:
            for folder in folders:
                node = status_trees.get(folder)
                if node and u["name"] in node.children:
                    child = node.children.pop(u["name"])
                    node.size -= child.size
                    node.count -= child.count
                    node.overdue_size -= child.overdue_size
                    node.warning_size -= child.warning_size
                n2 = notify_trees.get(folder)
                if n2 and u["name"] in n2.children:
                    child = n2.children.pop(u["name"])
                    n2.size -= child.size
                    n2.count -= child.count
                    n2.overdue_size -= child.overdue_size
                    n2.warning_size -= child.warning_size

    # --- one combined email to the owner
    reminders = [n for n in naming if n["due_reminder"]]
    has_news = bool(deleted or final_units or warned_units or reminders)
    owner_notices = []
    in_digest = bool(cfg.get("cc_admin_on_project_emails", True) and cfg.get("mail_to", "").strip())

    def notice(line, error=None):
        if error is not None:
            line = f"{line}  — email FAILED: {error}"
        owner_notices.append((line, None))

    lines = []
    if deleted:
        lines.append(f"Deleted: {len(deleted)} PROJECT folder(s) ({_bytes_fmt(sum(u['size'] for u in deleted))}): "
                     + ", ".join(f"{u['name']} (age {_fmt_age(u['age_days'])})" for u in deleted))
    if failed:
        # admin only — the user is not emailed about failed deletions
        owner_notices.append((f"Could NOT be deleted completely: {len(failed)} PROJECT folder(s) \u2014 "
                              f"will retry next run (user not emailed about this)",
                              [str(u["path"]) for u in failed]))
    if final_units:
        lines.append(f"Final notice: {', '.join(u['name'] for u in final_units)} "
                     f"({_bytes_fmt(sum(u['size'] for u in final_units))}) — due for deletion on the next "
                     f"scheduled run ({_deletion_date(0)})")
    if warned_units:
        lines.append("Warning: " + ", ".join(f"{u['name']} ({_bytes_fmt(u['size'])}) on "
                                             f"{_fmt_date(u['deletion_date'])}" for u in warned_units))
    if reminders:
        lines.append(f"File issue(s): {len(reminders)} item(s) outside a PROJECT<number> folder: "
                     + ", ".join(n["path"].name for n in reminders))

    if send_emails and has_news:
        greet = _user_greeting(system_name)
        paras = [greet]
        # Short summary only — names, ages, dates and sizes are in the
        # "Your PROJECT folders" table right below.
        def nf(us):
            return f"{len(us)} PROJECT folder{'s' if len(us) != 1 else ''}"

        if deleted:
            paras.append(f"{nf(deleted)} ({_bytes_fmt(sum(u['size'] for u in deleted))}) "
                         f"{'has' if len(deleted) == 1 else 'have'} been deleted.")
        if final_units:
            paras.append(f"Final notice: {nf(final_units)} "
                         f"({_bytes_fmt(sum(u['size'] for u in final_units))}) "
                         f"{'has' if len(final_units) == 1 else 'have'} reached the end of the retention period "
                         f"and will be deleted on the next scheduled run ({_deletion_date(0)}). This is a one-time "
                         f"final notice — please move any data you want to keep today.")
        if warned_units:
            first = min(u["deletion_date"] for u in warned_units)
            when = (f"on {_fmt_date(first)}" if len(warned_units) == 1
                    else f"soon, starting {_fmt_date(first)}")
            paras.append(f"{nf(warned_units)} ({_bytes_fmt(sum(u['size'] for u in warned_units))}) will be "
                         f"deleted {when}. Please move any data you want to keep.")
        naming_para = ("Some of your files are not located in the correct PROJECT folder. Please move their "
                       "contents into a PROJECT folder, as data kept outside a PROJECT folder is not safe "
                       "and could be deleted.")
        if naming:
            paras.append(naming_para)
        paras.append(_retention_rule_text(cfg))
        intro = "\n\n".join(paras)
        user_units = list(units)  # deleted folders stay in the table, marked "Deleted"
        proc_attachment = _proc_full_list(user_units, naming, folders, notify_min_kb(cfg) * 1024, system_name)
        table_text, table_html = _project_table(user_units, naming, cfg, for_user=True, trees=notify_trees,
                                                folders=folders, min_notify=notify_min_kb(cfg) * 1024,
                                                include_naming=False)
        box = (_naming_box(naming, folders=folders,
                           attachment_name=proc_attachment[0] if proc_attachment else None)
               if naming else None)
        if proc_attachment:
            note = f"Every file, with its deletion date, is listed in the attached file {proc_attachment[0]}."
            table_text += f"\n\n{note}"
            table_html += (f'<div style="font-size:12px; color:#6b7280; margin:-6px 0 14px;">Every file, with its '
                           f'deletion date, is listed in the attached file <b>{proc_attachment[0]}</b>.</div>')
        text_body, html_body = build_owner_notification(
            intro, notify_trees, int(cfg.get("folder_tree_max_children", 5)), 2, system_name=system_name,
            extra_text=table_text, extra_html=table_html,
            show_overview=not user_units,  # the PROJECT table already carries the bars
            insert_after={naming_para: box} if box else None,
        )
        if deleted:
            subject = f"{len(deleted)} PROJECT folder(s) deleted ({_bytes_fmt(sum(u['size'] for u in deleted))})"
        elif final_units:
            subject = (f"{len(final_units)} PROJECT folder(s) ({_bytes_fmt(sum(u['size'] for u in final_units))}) "
                       f"have reached the end of their retention period")
        elif warned_units:
            first = min(u["deletion_date"] for u in warned_units)
            subject = (f"{len(warned_units)} PROJECT folder(s) "
                       f"({_bytes_fmt(sum(u['size'] for u in warned_units))}) due for deletion on {_fmt_date(first)}")
        else:
            subject = "File issue(s) in your PROJECTS folder"
        kind = ("deleted" if deleted else "final_notice" if final_units else "warning" if warned_units
                else "naming")
        notif_path = export_owner_notification_html(entity["name"], kind, html_body, dry_run=dry_run)
        if notif_path:
            log(f"  Notification HTML exported to {notif_path}")
        recipient_cfg = dict(cfg)
        recipient_cfg["mail_to"] = entity["email"]
        try:
            dispatch_email(recipient_cfg, subject=f"{subject_prefix} {subject}", body=text_body, html_body=html_body,
                           attachments=[proc_attachment] if proc_attachment else None)
            for line in lines:
                notice(line)
            if persist:
                for n in naming:
                    new_state[n["key"]] = {"kind": "naming", "notified": now.isoformat()}
        except Exception as e:
            for line in lines:
                notice(line, e)
            log(f"  WARNING: failed to send notification email for {entity['name']}: {e}")
            # SAFETY: warnings / final notices that never arrived don't count as sent,
            # so they go out again next run (and nothing is deleted without one)
            for u in final_units + warned_units:
                new_state.pop(u["key"], None)
            if final_units or warned_units:
                log(f"  {len(final_units) + len(warned_units)} PROJECT folder(s) NOT marked as notified; "
                    f"they will be notified again next run.")
    elif dry_run and due_units:
        notice(f"Due for deletion: {', '.join(u['name'] for u in due_units)} "
               f"({_bytes_fmt(sum(u['size'] for u in due_units))}) — a real run would delete them now "
               f"(not deleted: dry run)")
    if skipped_changed:
        notice("Kept (changed during the run): " + ", ".join(u["name"] for u in skipped_changed))

    def files_of(us, notify=False):
        return (sum(u["notify_count" if notify else "count"] for u in us),
                sum(u["notify_size" if notify else "size"] for u in us))

    due_n, due_s = files_of(due_units)
    fin_n, fin_s = files_of(final_units)
    up_n, up_s = files_of(sc["upcoming"])
    del_n, del_s = files_of(deleted)
    fail_n, fail_s = files_of(failed)
    report = {
        "name": entity["name"],
        "due_count": due_n, "due_size": due_s,
        "final_notice_count": fin_n, "final_notice_size": fin_s,
        "upcoming_count": up_n, "upcoming_size": up_s,
        "deleted_count": del_n, "deleted_size": del_s,
        "delete_failed_count": fail_n, "delete_failed_size": fail_s,
        "removed_folders_count": 0, "removed_folders_failed_count": 0,
        "table_due_count": files_of(due_units, True)[0], "table_due_size": files_of(due_units, True)[1],
        "table_deleted_count": files_of(deleted, True)[0], "table_deleted_size": files_of(deleted, True)[1],
        "table_final_notice_count": files_of(final_units, True)[0],
        "table_final_notice_size": files_of(final_units, True)[1],
        "table_upcoming_count": files_of(sc["upcoming"], True)[0],
        "table_upcoming_size": files_of(sc["upcoming"], True)[1],
        "owner_email": entity["email"],
        "in_digest": in_digest,
        "unassigned": False,
        "owner_folders": folders,
        "owner_notices": owner_notices,
        "owner_total_size": sum(n.size for n in notify_trees.values()),
        "owner_warning_size": sum(n.warning_size for n in notify_trees.values()),
        "owner_overdue_size": sum(n.overdue_size for n in notify_trees.values()),
        "notify_trees": notify_trees,
        # Processing PC extras (PROJECTS details + run summary)
        "project_units": units,
        "naming_issues": naming,
        "project_folders_deleted": len(deleted),
        "project_folders_final": len(final_units),
        "project_folders_warned": len(warned_units),
        "project_folders_upcoming": len(sc["upcoming"]),
        "project_folders_failed": len(failed),
        "project_folders_kept_by_activity": sum(1 for u in units if u.get("kept_by_activity")),
    }
    return report, new_state, status_trees, folder_trees, folders


def process_excluded_entity(entity, log=print):
    """An "Excluded folder": only measured (size, files, newest/oldest change)
    for the admin summary and the Visualization (in magenta). Never deleted,
    no emails, no warning history."""
    trees, size, count, oldest, newest = {}, 0, 0, None, None
    for folder in entity["folders"]:
        node = _FolderNode()
        trees[str(folder)] = node
        for dirpath, dirnames, filenames in os.walk(folder):
            dirnames[:] = [d for d in dirnames if d.lower() not in SYSTEM_FOLDER_NAMES]
            try:
                rel = Path(dirpath).relative_to(folder).parts
            except ValueError:
                rel = ()
            for fn in filenames:
                try:
                    st = os.stat(os.path.join(dirpath, fn), follow_symlinks=False)
                except OSError:
                    continue
                _tree_add(node, rel, st.st_size)
                size += st.st_size
                count += 1
                oldest = st.st_mtime if oldest is None else min(oldest, st.st_mtime)
                newest = st.st_mtime if newest is None else max(newest, st.st_mtime)
        _mark_excluded(node)
    log(f"  EXCLUDED: {', '.join(str(f) for f in entity['folders'])} — {_bytes_fmt(size)} in "
        f"{count:,} file(s); never deleted, no emails")
    report = {
        "name": entity["name"].replace(" (excluded)", ""),
        "folders": [str(f) for f in entity["folders"]],
        "size": size, "count": count,
        "oldest": datetime.fromtimestamp(oldest) if oldest else None,
        "newest": datetime.fromtimestamp(newest) if newest else None,
    }
    return report, trees


def _excluded_section_text(excluded):
    if not excluded:
        return ""
    lines = ["EXCLUDED FOLDERS (never deleted, no emails):"]
    for r in excluded:
        span = (f", files changed {_fmt_date(r['oldest'])} – {_fmt_date(r['newest'])}"
                if r.get("oldest") else "")
        lines.append(f"  {r['name']}: {_bytes_fmt(r['size'])} in {r['count']:,} file(s){span}")
        for f in r["folders"]:
            lines.append(f"     {f}")
    return "\n".join(lines)


def _excluded_section_html(excluded):
    if not excluded:
        return ""

    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    gmax = max((r["size"] for r in excluded), default=1) or 1
    rows = []
    for r in excluded:
        span = (f"{_fmt_date(r['oldest'])} – {_fmt_date(r['newest'])}" if r.get("oldest") else "—")
        used = _viz_size_split(r["size"], 0, 0, gmax)[0] if r["size"] else 0
        pct = max(1, round(used * 100)) if r["size"] else 0
        bar = ('<table role="presentation" width="90" cellpadding="0" cellspacing="0" style="width:90px; '
               'border-collapse:collapse;"><tr>'
               + (f'<td width="{pct}%" bgcolor="{EXCLUDED_COLOR}" style="background-color:{EXCLUDED_COLOR}; '
                  f'font-size:1px; line-height:10px;">&nbsp;</td>' if pct else "")
               + (f'<td width="{100 - pct}%" bgcolor="#e8e8ea" style="background-color:#e8e8ea; font-size:1px; '
                  f'line-height:10px;">&nbsp;</td>' if pct < 100 else "")
               + "</tr></table>")
        paths = "<br>".join(f'<span style="color:#6b7280; font-size:11px;">{esc(f)}</span>' for f in r["folders"])
        rows.append(f'<tr><td style="padding:5px 8px; border-top:1px solid #e5e7eb;">{bar}</td>'
                    f'<td style="padding:5px 8px; border-top:1px solid #e5e7eb;"><b>{esc(r["name"])}</b><br>{paths}</td>'
                    f'<td style="padding:5px 8px; border-top:1px solid #e5e7eb; text-align:right;">{_bytes_fmt(r["size"])}</td>'
                    f'<td style="padding:5px 8px; border-top:1px solid #e5e7eb;">{r["count"]:,}</td>'
                    f'<td style="padding:5px 8px; border-top:1px solid #e5e7eb;">{span}</td></tr>')
    th = 'style="font-size:11px; color:#6b7280; font-weight:normal; text-align:left; padding:5px 8px;"'
    return (f'<div style="font-family:Arial,Helvetica,sans-serif; margin:18px 0 6px;">'
            f'<div style="font-weight:bold; font-size:14px; margin-bottom:4px;">'
            f'<span style="display:inline-block; width:10px; height:10px; background:{EXCLUDED_COLOR};"></span>'
            f'&nbsp;Excluded folders <span style="font-weight:normal; color:#6b7280;">'
            f'— never deleted, no emails (General tab → Excluded folders)</span></div>'
            f'<table style="border-collapse:collapse; width:100%; font-size:13px; border:1px solid #e5e7eb;">'
            f'<tr><th {th}></th><th {th}>FOLDER</th><th {th}>SIZE</th><th {th}>FILES</th>'
            f'<th {th}>FILES CHANGED</th></tr>' + "".join(rows) + "</table></div>")


def process_naming_only_entity(entity, cfg, state, log, dry_run, send_emails, label_as_test=True, now=None):
    """Processing PC: items directly inside a PROJECTS folder that are not an
    email-named user folder. Reported to the admin (digest, or a direct email
    at most every NAMING_REMINDER_DAYS if the digest is off); never deleted."""
    now = now or datetime.now()
    naming, new_state = [], {}
    for p in entity.get("naming_paths", []):
        size, count = _item_size(p)
        if count == 0 and Path(p).is_dir():
            continue  # empty folder — nothing to report
        key = str(Path(p).resolve())
        rec = state.get(key)
        last = None
        if isinstance(rec, dict) and rec.get("kind") == "naming" and rec.get("notified"):
            try:
                last = datetime.fromisoformat(rec["notified"])
            except ValueError:
                pass
        is_dir = Path(p).is_dir()
        naming.append({"path": Path(p), "key": key, "is_dir": is_dir, "size": size, "count": count,
                       "level": "projects",
                       "last_notified": last,
                       "due_reminder": last is None or (now - last).days >= NAMING_REMINDER_DAYS})
        if last:
            new_state[key] = {"kind": "naming", "notified": last.isoformat()}
    for n in naming:
        log(f"  FILE ISSUE (PROJECTS level): {n['path']} ({'folder' if n['is_dir'] else 'file'}, "
            f"{_bytes_fmt(n['size'])}) — not named like an email address; left untouched")
    in_digest = bool(cfg.get("cc_admin_on_project_emails", True) and cfg.get("mail_to", "").strip())
    persist = (not dry_run) or (send_emails and not label_as_test)
    reminders = [n for n in naming if n["due_reminder"]]
    if send_emails and reminders and not in_digest and cfg.get("mail_to", "").strip():
        tag = _subject_tag("[Cleanup TEST]" if (dry_run and label_as_test) else "[Cleanup]",
                           cfg.get("system_name", ""))
        body = (f"{ADMIN_GREETING}\n\nThe following item(s) inside a PROJECTS folder are not user folders "
                f"named like an email address. They are not managed by the automatic cleanup:\n\n"
                + _naming_box(naming)[0].split("\n", 1)[1] + f"\n\n{EMAIL_SIGNATURE}\n")
        try:
            dispatch_email(cfg, subject=f"{tag} PROJECTS file issue(s)", body=body)
        except Exception as e:
            log(f"  WARNING: failed to send file-issue email: {e}")
    if persist and reminders:
        for n in naming:
            new_state[n["key"]] = {"kind": "naming", "notified": now.isoformat()}
    folders = [str(f) for f in entity["folders"]]
    report = {
        "name": entity["name"],
        "due_count": 0, "due_size": 0, "final_notice_count": 0, "final_notice_size": 0,
        "upcoming_count": 0, "upcoming_size": 0, "deleted_count": 0, "deleted_size": 0,
        "delete_failed_count": 0, "delete_failed_size": 0,
        "removed_folders_count": 0, "removed_folders_failed_count": 0,
        "owner_email": None, "in_digest": in_digest, "unassigned": True, "naming_only": True,
        "owner_folders": [str(n["path"]) for n in naming], "owner_notices": [],
        "owner_total_size": sum(n["size"] for n in naming), "owner_warning_size": 0, "owner_overdue_size": 0,
        "notify_trees": {},
        "naming_issues": naming,
    }
    return report, new_state, {}, {}, folders


_DIGEST_MAX_DETAIL_LINES = 50


def build_admin_digest(reports, max_children, system_name="", require_news=True, as_section=False,
                       min_kb=0, dry_run=False):
    """
    The admin's "PROJECTS details" for one run: every PROJECTS owner that was
    notified this run OR still has data upcoming/overdue (or file issues),
    plus the same for unassigned PROJECTS subfolders.
    Per entry: folder(s), current status (total / upcoming / overdue), one
    line per notification with its deletion date, the PROJECT folder table
    (Processing PC), file issues, the same colored visualization the owners
    receive (depth 2) and — for unassigned folders only — the affected files.

    as_section=True (the normal case): rendered as a section appended to the
    run summary email — an "Overview" table first (who got what this run, plus
    per-user due/final-notice/upcoming figures, files >= min_kb only), then
    the per-user boxes. Returns (text, html, n_owners, n_unassigned, has_news).
    as_section=False: a standalone email (used only when the run summary is
    switched off). Returns (text_body, html_body, n_owners, n_unassigned).

    require_news: return None unless something NEW happened this run (a
    notification, deletion, failed email or a due file-issue reminder) — so
    a standalone email isn't repeated every run. None also if nothing at all
    to report. Visualizations use each report's "notify_trees" (files >= the
    notification size limit only).
    """
    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    # Every PROJECTS folder that got a notification this run OR still has
    # data upcoming/overdue (>= the notification size limit) — so a user
    # notified in an earlier run stays visible until their data is gone.
    entries = [
        r for r in reports
        if r.get("in_digest")
        and (r.get("owner_notices") or r.get("owner_warning_size") or r.get("owner_overdue_size")
             or r.get("naming_issues")
             or any(u.get("kept_by_activity") or u.get("reset") for u in r.get("project_units") or []))
    ]
    if not entries:
        return None
    # Standalone email (require_news=True, i.e. run summary switched off): only
    # send when something NEW happened this run (a notification went out, a
    # deletion, a failed email, or a file issue due for a reminder). Users who
    # are merely still waiting are listed when it does go out, but never
    # trigger one on their own — otherwise every scheduled run would repeat it.
    # As a section of the run summary (require_news=False) it is always added.
    has_news = any(r.get("owner_notices")
                   or any(n.get("due_reminder") for n in (r.get("naming_issues") or []))
                   for r in entries)
    if require_news and not has_news:
        return None
    def rank(r):
        kinds = [line for line, _ in r.get("owner_notices") or []]
        if any(k.startswith(("Deleted", "Due for deletion")) or "could not" in k.lower() for k in kinds):
            return 0
        if any(k.startswith("Final notice") for k in kinds):
            return 1
        if kinds or r.get("naming_issues"):
            return 2
        if any(u.get("kept_by_activity") or u.get("reset") for u in r.get("project_units") or []):
            return 2  # Processing PC: show folders kept alive by recent changes
        return 3  # nothing new this run — already notified earlier, waiting

    def urgency(r):
        return (rank(r), -(r.get("owner_overdue_size", 0) + r.get("owner_warning_size", 0)))

    owners = sorted((r for r in entries if r.get("owner_email")), key=urgency)
    unassigned = sorted((r for r in entries if not r.get("owner_email")), key=urgency)

    parts = []
    if owners:
        parts.append(f"{len(owners)} PROJECTS user(s)")
    if unassigned:
        parts.append(f"{len(unassigned)} unassigned PROJECTS folder(s)")
    intro = (f"This is an overview of {' and '.join(parts)} with data at or near the end of the "
             f"storage period, including the notifications sent in this run.")

    if as_section:
        # appended to the run summary: no greeting / system header of its own
        text = ["", "PROJECTS DETAILS", "=" * 60, ""]
        html = [
            '<div style="font-family:Arial,sans-serif; font-size:14px; color:#222; max-width:760px; '
            'margin-top:26px; padding-top:14px; border-top:2px solid #e5e7eb;">',
            '<div style="font-size:18px; font-weight:bold; color:#111;">PROJECTS details</div>',
            f'<div style="margin:2px 0 6px; font-size:12px; color:#6b7280;">Users with data at or near the '
            f'end of the storage period, and the notifications sent in this run.</div>',
        ]
    else:
        text = [ADMIN_GREETING, "", intro, ""]
        html = [
            '<div style="font-family:Arial,sans-serif; font-size:14px; color:#222; max-width:760px;">',
            (f'<p style="margin:0 0 12px; font-size:16px; font-weight:bold; color:#333;">{esc(system_name)}</p>'
             if system_name else ""),
            f'<p style="margin:0 0 10px;">{esc(ADMIN_GREETING)}</p>',
            f'<p style="margin:0 0 18px;">{esc(intro)}</p>',
        ]

    def add_section(title, group, heading=True):
        if not group:
            return
        if heading:
            text.extend([title, "=" * len(title), ""])
            html.append(f'<h3 style="margin:22px 0 8px; font-size:15px; color:#333;">{esc(title)}</h3>')
        else:
            html.append('<div style="height:10px;"></div>')
        active = [r for r in group if rank(r) < 3]
        waiting = [r for r in group if rank(r) == 3]
        for r in active:
            label = r["owner_email"] or r["name"]
            status = (f"{_bytes_fmt(r['owner_total_size'])} total, {_bytes_fmt(r['owner_warning_size'])} "
                      f"{upcoming_label()}, {_bytes_fmt(r['owner_overdue_size'])} {due_label()}")
            text.append(label)
            text.append(f"  Folder(s): {', '.join(r['owner_folders'])}")
            text.append(f"  Current status: {status}")
            html.append(
                '<div style="margin:0 0 18px; padding:12px 14px; border:1px solid #ddd; border-radius:6px;">'
                f'<p style="margin:0 0 4px; font-size:15px; font-weight:bold;">{esc(label)}</p>'
                f'<p style="margin:0 0 2px; color:#555; font-size:12px; {_PATH_WRAP_CSS}">'
                f'{", ".join(_path_html(f) for f in r["owner_folders"])}</p>'
                f'<p style="margin:0 0 8px; color:#555; font-size:12px;">Current status: {esc(status)}</p>'
                '<ul style="margin:0 0 10px; padding-left:20px;">'
            )
            for line, details in r["owner_notices"]:
                text.append(f"  - {line}")
                html.append(f'<li style="margin:0 0 4px;">{esc(line)}')
                if details:
                    shown = details[:_DIGEST_MAX_DETAIL_LINES]
                    more = len(details) - len(shown)
                    text.extend(f"      {d}" for d in shown)
                    if more > 0:
                        text.append(f"      ... and {more} more file(s)")
                    html.append(
                        '<div style="margin:4px 0 0; font-family:Consolas,Menlo,monospace; font-size:11px; '
                        'color:#444; white-space:pre-wrap; ' + _PATH_WRAP_CSS + '">'
                        + "\n".join(_path_html(d) for d in shown)
                        + (f"\n... and {more} more file(s)" if more > 0 else "")
                        + "</div>"
                    )
                html.append("</li>")
            html.append("</ul>")
            if r.get("project_units") is not None or r.get("naming_issues"):
                # Processing PC: every PROJECT folder with its age, plus file issues
                t_text, t_html = _project_table(r.get("project_units") or [], r.get("naming_issues") or [], None)
                if t_text:
                    text.extend("  " + ln for ln in t_text.replace("Your PROJECT folders", "PROJECT folders")
                                .split("\n"))
                    html.append(t_html.replace("Your PROJECT folders", "PROJECT folders"))
            if r.get("notify_trees"):
                html.append(render_visualization_email_html(r.get("notify_trees") or {}, max_children, 2))
            html.append("</div>")
            text.append("")

        if waiting:
            # already notified in an earlier run, nothing new — one compact line each
            head = "Waiting \u2014 already notified earlier, nothing new this run"
            text.append(head + ":")
            rows = []
            for r in waiting:
                label = r["owner_email"] or r["name"]
                parts_ = []
                if r.get("owner_overdue_size"):
                    parts_.append(f"{_bytes_fmt(r['owner_overdue_size'])} {due_label()}")
                if r.get("owner_warning_size"):
                    parts_.append(f"{_bytes_fmt(r['owner_warning_size'])} {upcoming_label()}")
                text.append(f"  - {label}: {', '.join(parts_)}")
                cells = []
                if r.get("owner_overdue_size"):
                    cells.append(f'<span style="color:#c0392b;">{esc(_bytes_fmt(r["owner_overdue_size"]))} {due_label(True)}</span>')
                if r.get("owner_warning_size"):
                    cells.append(f'<span style="color:#d9822b;">{esc(_bytes_fmt(r["owner_warning_size"]))} {esc(upcoming_label())}</span>')
                rows.append(
                    '<tr><td style="padding:4px 8px; border-top:1px solid #eee;">' + esc(label) + "</td>"
                    '<td align="right" style="padding:4px 8px; border-top:1px solid #eee; white-space:nowrap; '
                    'font-size:12px;">' + " \u00b7 ".join(cells) + "</td></tr>"
                )
            text.append("")
            html.append(
                f'<div style="margin:0 0 18px; font-size:12px; color:#555;">{esc(head)}</div>'
                '<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
                'style="border-collapse:collapse; font-size:13px; margin:-12px 0 18px;">' + "".join(rows) + "</table>"
            )

    if as_section:
        # --- overview: who was notified this run, and with what
        kind_style = [("Final notice", "#c0392b"), ("Deleted", "#2e8b57"), ("Due for deletion", "#c0392b"),
                      ("Could NOT", "#c0392b"), ("Warning", "#d9822b"), ("File issue(s)", "#d9822b"),
                      ("Kept", "#2e8b57")]

        def kinds_of(r):
            out = []
            for line, _ in r.get("owner_notices") or []:
                label, color = next(((k, c) for k, c in kind_style if line.startswith(k)),
                                    (line.split(":")[0][:30], "#555"))
                if label == "Could NOT":
                    label = "Could not delete"
                if "user not emailed" in line:
                    label += " (admin only)"
                failed = "email FAILED" in line
                out.append((label + (" (email FAILED)" if failed else ""), "#c0392b" if failed else color))
            if r.get("naming_only") or (not r.get("owner_email") and r.get("naming_issues")):
                out.append(("File issue(s) (admin only)", "#d9822b"))
            return out

        overview = owners + unassigned
        first_col = "Due now" if dry_run else "Deleted"
        GREY_ = "#6b7280"

        def cell(n, size, color):
            if not n:
                return '<td align="right" style="padding:5px 8px; border-top:1px solid #eee; color:#d1d5db;">\u2013</td>'
            return (f'<td align="right" style="padding:5px 8px; border-top:1px solid #eee; white-space:nowrap;">'
                    f'<b style="color:{color};">{n}</b>&nbsp;&nbsp;<span style="color:{GREY_}; font-size:12px;">'
                    f'({esc(_bytes_fmt(size))})</span></td>')

        text.append("Overview" + (f" (files of {min_kb} KB or more)" if min_kb else "") + ":")
        rows = []
        for r in overview:
            label = r["owner_email"] or r["name"]
            kinds = kinds_of(r)
            dn, ds, fn_, fs, un, us = _table_figures(r, dry_run)
            sent = ", ".join(k for k, _ in kinds) or "nothing new"
            text.append(f"  - {label}: this run: {sent}; {first_col.lower()}: {dn} ({_bytes_fmt(ds)}), "
                        f"final notice: {fn_} ({_bytes_fmt(fs)}), upcoming: {un} ({_bytes_fmt(us)})")
            pills = " ".join(
                f'<span style="display:inline-block; margin:1px 4px 1px 0; padding:1px 7px; border-radius:9px; '
                f'background:#f3f4f6; color:{c}; font-size:12px; font-weight:bold;">{esc(k)}</span>'
                for k, c in kinds) or f'<span style="color:{GREY_}; font-size:12px;">nothing new</span>'
            rows.append(
                f'<tr><td style="padding:5px 8px; border-top:1px solid #eee;">{_path_html(label)}</td>'
                f'<td style="padding:5px 8px; border-top:1px solid #eee;">{pills}</td>'
                + cell(dn, ds, "#c0392b" if dry_run else "#2e8b57") + cell(fn_, fs, "#c0392b")
                + cell(un, us, "#d9822b") + "</tr>")
        th = (f'style="padding:5px 8px; font-size:11px; color:{GREY_}; text-transform:uppercase; '
              f'font-weight:normal; border-bottom:1px solid #e5e7eb;"')
        html.append(
            '<div style="font-size:13px; font-weight:bold; margin:12px 0 4px;">Overview'
            + (f' <span style="font-weight:normal; font-size:11px; color:{GREY_};">\u00b7 file counts: only files '
               f'of {min_kb} KB or more</span>' if min_kb else "") + '</div>'
            '<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
            'style="border-collapse:collapse; font-size:13px; border:1px solid #e5e7eb; margin:0 0 6px;">'
            f'<tr><th align="left" {th}>User</th><th align="left" {th}>This run</th>'
            f'<th align="right" {th}>{first_col}</th><th align="right" {th}>Final notice</th>'
            f'<th align="right" {th}>Upcoming</th></tr>'
            + "".join(rows) + "</table>")
        text.append("")
    add_section("PROJECTS users", owners, heading=not as_section)
    add_section("Unassigned PROJECTS folders", unassigned)
    html.append("</div>")
    if as_section:
        return "\n".join(text).rstrip() + "\n", "".join(html), len(owners), len(unassigned), has_news
    return "\n".join(text).rstrip() + "\n", "".join(html), len(owners), len(unassigned)


def build_summary_html(reports, max_age_days, system_name="", delete_outside_projects=None,
                       dry_run=False, unreadable=(), when=None, digest_enabled=True, min_kb=0, rule=None,
                       details_below=False):
    """HTML version of the admin run summary email: header, alerts (only when
    something went wrong), four status tiles and a per-folder table of what's
    pending. build_summary_text() stays the plain-text version."""
    fmt = _bytes_fmt
    when = when or datetime.now()

    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    def tot(key):
        return sum(r.get(key, 0) for r in reports)

    due_n, due_s = tot("due_count"), tot("due_size")
    fin_n, fin_s = tot("final_notice_count"), tot("final_notice_size")
    up_n, up_s = tot("upcoming_count"), tot("upcoming_size")
    del_n, del_s = tot("deleted_count"), tot("deleted_size")
    del_fail, del_fail_s = tot("delete_failed_count"), tot("delete_failed_size")
    rm_folders, rm_fail = tot("removed_folders_count"), tot("removed_folders_failed_count")
    out_n, out_s = tot("outside_projects_overdue_count"), tot("outside_projects_overdue_size")

    RED, ORANGE, GREEN, GREY = "#c0392b", "#d9822b", "#2e8b57", "#6b7280"
    FONT = "font-family:Arial,Helvetica,sans-serif;"

    # --- header
    title = "Run summary" + (f" · {esc(system_name)}" if system_name else "")
    meta = [f"{when:%a %d %b %Y, %H:%M}",
            (esc(rule) if rule else f"deletes files older than <b>{max_age_days} days</b>")]
    if delete_outside_projects is not None:
        meta.append("outside PROJECTS: " + ("<b style=\"color:%s;\">deletion ENABLED</b>" % RED
                                            if delete_outside_projects else "report only"))
    badge = ('<span style="display:inline-block; margin-left:8px; padding:2px 8px; border-radius:10px; '
             'background:#eef2ff; color:#3949ab; font-size:11px; font-weight:bold; vertical-align:middle;">'
             'DRY RUN — nothing deleted</span>' if dry_run else "")
    html = [
        f'<div style="{FONT} font-size:14px; color:#222; max-width:640px;">',
        f'<p style="margin:0 0 14px;">{esc(ADMIN_GREETING)}</p>',
        f'<div style="font-size:18px; font-weight:bold; color:#111;">{title}{badge}</div>',
        f'<div style="margin:2px 0 14px; font-size:12px; color:{GREY};">{" · ".join(meta)}</div>',
    ]

    # --- alerts (only when something needs attention)
    alerts = []
    for u in unreadable:
        alerts.append(f"Folder skipped, not scanned: {esc(u)}")
    if del_fail:
        alerts.append(f"<b>{del_fail} file(s) could not be deleted</b> — retried next run (permissions?)")
    if rm_fail:
        alerts.append(f"{rm_fail} empty subfolder(s) could not be removed")
    all_issues = sorted((n for r in reports for n in r.get("naming_issues") or []),
                        key=lambda n: _natural_key(n["path"]))
    for n in all_issues[:NAMING_LIST_MAX]:
        alerts.append(f"File issue (not managed, not deleted): {_path_html(str(n['path']))}")
    if len(all_issues) > NAMING_LIST_MAX:
        alerts.append(f"\u2026 and {len(all_issues) - NAMING_LIST_MAX} more file issue(s) \u2014 see the PROJECTS details")
    if alerts:
        html.append(
            f'<div style="margin:0 0 14px; padding:10px 12px; background:#fdecea; border-left:4px solid {RED}; '
            f'border-radius:4px; font-size:13px; color:#7f1d1d;">'
            + "<br>".join(f"⚠ {a}" for a in alerts) + "</div>"
        )

    # --- 4 tiles
    uc = _user_counts(reports)

    def ttot(key, fallback):
        return sum(r.get(key, r.get(fallback, 0)) for r in reports)

    # files below the "small files" limit: counted in the tiles, left out of the table
    small = {
        "due": due_n - ttot("table_due_count", "due_count"),
        "deleted": del_n - ttot("table_deleted_count", "deleted_count"),
        "final": fin_n - ttot("table_final_notice_count", "final_notice_count"),
        "upcoming": up_n - ttot("table_upcoming_count", "upcoming_count"),
    }

    def tile(label, n, size, color, note, users=0, users_note="", small_n=0):
        muted = n == 0 and users == 0
        c = "#9ca3af" if muted else color
        user_line = (f'<div style="font-size:13px; font-weight:bold; color:{"#9ca3af" if not users else "#374151"}; '
                     f'margin-top:4px;">{_plural(users, "user")}'
                     + (f' <span style="font-weight:normal; font-size:11px; color:{GREY};">{users_note}</span>'
                        if users_note else "") + "</div>")
        return (
            f'<td width="25%" style="padding:10px 10px 9px; border:1px solid #e5e7eb; border-top:3px solid {c}; '
            f'border-radius:4px; background:#fff; vertical-align:top;">'
            f'<div style="font-size:11px; color:{GREY}; text-transform:uppercase; letter-spacing:0.4px;">{label}</div>'
            f'<div style="line-height:1.3;"><span style="font-size:22px; font-weight:bold; '
            f'color:{c if not muted else "#9ca3af"};">{n}</span>'
            f'<span style="font-size:12px; color:{GREY};"> {"file" if n == 1 else "files"}</span></div>'
            f'<div style="font-size:12px; color:{"#9ca3af" if n == 0 else "#374151"};">'
            f'{"&nbsp;" if n == 0 else esc(fmt(size))}</div>'
            + (f'<div style="font-size:11px; color:{GREY};">incl. {small_n} under {min_kb} KB</div>'
               if small_n > 0 and min_kb else "")
            + user_line +
            f'<div style="font-size:11px; color:#9ca3af; margin-top:2px;">{note}</div></td>'
        )

    html.append(
        '<table role="presentation" cellpadding="0" cellspacing="6" width="100%" '
        'style="border-collapse:separate; margin:0 -6px 6px;"><tr>'
        # A real run deletes everything that is due, so "Due now" would just
        # repeat "Deleted" — show what could NOT be deleted instead. In a dry
        # run nothing is deleted, so "Due now" is what a real run would delete.
        + (tile("Due now", due_n, due_s, RED, "a real run would delete", uc["due"], small_n=small["due"])
           + tile("Deleted", 0, 0, GREEN, "dry run")
           if dry_run else
           tile("Deleted", del_n, del_s, GREEN, "this run", uc["deleted"], small_n=small["deleted"])
           + tile("Could not delete", del_fail, del_fail_s, RED, "retried next run", uc["failed"]))
        + tile("Final notices", fin_n, fin_s, RED, "deleted next run", uc["final"], small_n=small["final"])
        + tile("Upcoming", up_n, up_s, ORANGE, "within warning window", uc["upcoming"],
               f"\u00b7 {uc['warned']} warned this run", small_n=small["upcoming"])
        + "</tr></table>"
    )

    # --- small info line
    info = []
    if out_n:
        info.append(f"Outside PROJECTS, past threshold, not deleted: <b>{out_n} file(s) · {esc(fmt(out_s))}</b>")
    if rm_folders:
        info.append(f"Empty subfolders removed: {rm_folders}")
    bits = _project_summary_bits(reports)
    if bits:
        info.append(esc(bits[0] + " — " + ", ".join(bits[1:])))
    info.append(f"Folder groups scanned: {len(reports)}")
    html.append(f'<div style="margin:4px 0 16px; font-size:12px; color:{GREY};">' + " &nbsp;·&nbsp; ".join(info) + "</div>")

    # --- per-folder table (only folders with something pending)
    # With the PROJECTS details appended to this email, users are shown there
    # (with their figures) — the table here then only lists the other folders.
    active = _table_rows([r for r in reports if not (details_below and r.get("in_digest"))], dry_run)
    if active:
        def cell(n, size, color):
            if not n:
                return '<td align="right" style="padding:6px 8px; color:#d1d5db;">–</td>'
            return (f'<td align="right" style="padding:6px 8px; white-space:nowrap;">'
                    f'<b style="color:{color};">{n}</b>&nbsp;&nbsp;'
                    f'<span style="color:{GREY}; font-size:12px;">({esc(fmt(size))})</span></td>')
        rows = []
        for i, (r, (dn, ds, fn_, fs, un, us)) in enumerate(active[:25]):
            bg = "#fafafa" if i % 2 else "#ffffff"
            rows.append(
                f'<tr style="background:{bg};">'
                f'<td style="padding:6px 8px;">{_path_html(r["name"])}</td>'
                + cell(dn, ds, RED if dry_run else GREEN) + cell(fn_, fs, RED) + cell(un, us, ORANGE)
                + "</tr>"
            )
        more = (f'<tr><td colspan="4" style="padding:6px 8px; color:{GREY}; font-size:12px;">'
                f'… and {len(active) - 25} more folder(s)</td></tr>' if len(active) > 25 else "")
        th = f'style="padding:6px 8px; font-size:11px; color:{GREY}; text-transform:uppercase; font-weight:normal; border-bottom:1px solid #e5e7eb;"'
        html.append(
            '<div style="font-size:13px; font-weight:bold; margin:0 0 4px;">By folder'
            + (f' <span style="font-weight:normal; font-size:11px; color:{GREY};">· only files of '
               f'{min_kb} KB or more (smaller files are counted above, not here)</span>' if min_kb else "")
            + '</div>'
            '<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
            'style="border-collapse:collapse; font-size:13px; border:1px solid #e5e7eb;">'
            f'<tr><th align="left" {th}>Folder</th><th align="right" {th}>{"Due now" if dry_run else "Deleted"}</th>'
            f'<th align="right" {th}>Final notice</th><th align="right" {th}>Upcoming</th></tr>'
            + "".join(rows) + more + "</table>"
        )
    elif not details_below:
        html.append(f'<p style="color:{GREEN}; font-size:13px;">✔ Nothing due or upcoming in any folder.</p>')

    if digest_enabled:
        # only when the PROJECTS details are NOT part of this email (run summary sent separately)
        html.append('<p style="margin:14px 0 0; font-size:11px; color:#9ca3af;">Per-user details and '
                    'visualizations are in the separate PROJECTS notifications email.</p>')
    html.append("</div>")
    return "".join(html)


def _table_figures(r, dry_run=True):
    """(due_or_deleted_n, _s, final_n, final_s, up_n, up_s) of one report for
    the per-folder tables — only files >= the notification size limit (falls
    back to the full figures for reports that don't carry them). The first
    pair is "due now" in dry runs and "deleted" in real runs."""
    first = ((r.get("table_due_count", r["due_count"]), r.get("table_due_size", r["due_size"]))
             if dry_run else
             (r.get("table_deleted_count", r["deleted_count"]), r.get("table_deleted_size", r["deleted_size"])))
    return (
        *first,
        r.get("table_final_notice_count", r.get("final_notice_count", 0)),
        r.get("table_final_notice_size", r.get("final_notice_size", 0)),
        r.get("table_upcoming_count", r["upcoming_count"]), r.get("table_upcoming_size", r["upcoming_size"]),
    )


def _table_rows(reports, dry_run=True):
    rows = []
    for r in reports:
        f = _table_figures(r, dry_run)
        if f[0] or f[2] or f[4]:
            rows.append((r, f))
    rows.sort(key=lambda rf: rf[1][1] + rf[1][3] + rf[1][5], reverse=True)
    return rows


def build_schedule_change_email(cfg, event, backend, schedule_desc=None):
    """
    (subject, text, html) for the admin notice sent whenever scheduled runs
    are enabled, disabled, paused or resumed. `cfg` should be the SAVED settings
    — the ones the scheduled runs will actually use.
    event: "ENABLED" | "DISABLED" | "PAUSED" | "RESUMED".
    """
    system_name = cfg.get("system_name", "")
    try:
        host, user = socket.gethostname(), getpass.getuser()
    except Exception:
        host, user = "this computer", "?"
    now = datetime.now()
    what = {
        "ENABLED": "Scheduled runs were ENABLED",
        "DISABLED": "Scheduled runs were DISABLED",
        "PAUSED": "Scheduled runs were PAUSED",
        "RESUMED": "Scheduled runs were RESUMED",
    }[event]
    who = f"user {user}" + (f", system {system_name}" if system_name else "")
    lines = [
        ADMIN_GREETING, "",
        f"{what} on {host} ({who}) on {now:%a %d %b %Y, %H:%M}.",
        "",
    ]
    rows = []
    note = ""
    if event == "DISABLED":
        note = "No scheduled runs will happen on this computer until they are enabled again."
        lines.append(note)
    elif event == "PAUSED":
        note = ("Scheduled runs on this computer do nothing until they are resumed "
                "(manual \u201cRun Now\u201d still works).")
        lines.append(note)
    else:
        schedule = schedule_desc or describe_schedule(cfg.get("scan_time", "07:00"),
                                                      schedule_interval_minutes(cfg))
        mode = ("DRY RUN \u2014 notifies, never deletes" if cfg.get("scheduled_dry_run", False)
                else "REAL \u2014 overdue files are deleted")
        offsets = ", ".join(str(o) for o in sorted(set(cfg.get("warning_offsets_days", [])), reverse=True))
        outside = "DELETION ENABLED" if cfg.get("delete_outside_projects", False) else "report only"
        rows = [
            ("Schedule:", f"{schedule} ({backend})"),
            ("Mode:", mode),
            ("Deletion rule:", f"{retention_description(cfg)} (warnings {offsets or 'none'} days before)"),
            ("Outside PROJECTS:", outside),
        ]
        lines += [f"{label:<19}{value}" for label, value in rows]
        if cfg.get("paused", False) and event == "ENABLED":
            note = "The tool is currently PAUSED \u2014 runs do nothing until resumed."
            lines.append("NOTE: " + note)
        lines += ["", "Watched folders:"] + ([f"  {f}" for f in cfg.get("folders", [])] or ["  (none)"])
    subject = _subject_tag("[Cleanup]", system_name) + f" Scheduled runs {event.lower()}"
    html = _schedule_change_html(event, host, user, system_name, now, rows, note,
                                 cfg.get("folders", []) if event in ("ENABLED", "RESUMED") else None,
                                 dry=cfg.get("scheduled_dry_run", False),
                                 outside_on=cfg.get("delete_outside_projects", False))
    return subject, "\n".join(lines) + "\n", html


def _schedule_change_html(event, host, user, system_name, now, rows, note, folders, dry=False,
                          outside_on=False):
    """Email-safe HTML version of the scheduled-runs notice, styled like
    the run summary: status badge, a small settings table, folder list."""
    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    RED, ORANGE, GREEN, GREY, BLUE = "#c0392b", "#d9822b", "#2e8b57", "#6b7280", "#3949ab"
    color = {"ENABLED": GREEN, "RESUMED": GREEN, "PAUSED": ORANGE, "DISABLED": GREY}[event]
    bg = {"ENABLED": "#e8f5ee", "RESUMED": "#e8f5ee", "PAUSED": "#fdf1e6", "DISABLED": "#f3f4f6"}[event]

    def pill(text, fg, back):
        return (f'<span style="display:inline-block; padding:2px 8px; border-radius:10px; background:{back}; '
                f'color:{fg}; font-size:11px; font-weight:bold; vertical-align:middle;">{text}</span>')

    title = "Scheduled runs"
    meta = [f"{now:%a %d %b %Y, %H:%M}", f"computer <b>{_path_html(host)}</b>", f"user <b>{esc(user)}</b>"]
    if system_name:
        meta.append(f"system <b>{esc(system_name)}</b>")
    html = [
        '<div style="font-family:Arial,Helvetica,sans-serif; font-size:14px; color:#222; max-width:640px;">',
        f'<p style="margin:0 0 14px;">{esc(ADMIN_GREETING)}</p>',
        f'<div style="font-size:18px; font-weight:bold; color:#111;">{title} '
        f'{pill(event, color, bg)}</div>',
        f'<div style="margin:2px 0 14px; font-size:12px; color:{GREY};">{" · ".join(meta)}</div>',
    ]
    if note:
        html.append(f'<div style="margin:0 0 14px; padding:10px 12px; background:{bg}; '
                    f'border-left:4px solid {color}; border-radius:4px; font-size:13px;">{esc(note)}</div>')
    if rows:
        styled = []
        for label, value in rows:
            v = esc(value)
            if label == "Mode:":
                v = (pill("DRY RUN", BLUE, "#eef2ff") + " &nbsp;notifies, never deletes" if dry
                     else pill("REAL", RED, "#fdecea") + " &nbsp;overdue files are deleted")
            elif label == "Outside PROJECTS:" and outside_on:
                v = f'<b style="color:{RED};">deletion ENABLED</b>'
            styled.append(
                f'<tr><td style="padding:7px 10px; color:{GREY}; font-size:12px; white-space:nowrap; '
                f'border-bottom:1px solid #f0f0f0; vertical-align:top;">{esc(label.rstrip(":"))}</td>'
                f'<td style="padding:7px 10px; border-bottom:1px solid #f0f0f0;">{v}</td></tr>')
        html.append('<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
                    'style="border-collapse:collapse; font-size:13px; border:1px solid #e5e7eb; '
                    'margin:0 0 16px;">' + "".join(styled) + "</table>")
    if folders is not None:
        items = "".join(f'<div style="padding:3px 0; font-family:Menlo,Consolas,monospace; font-size:12px;">'
                        f'{_path_html(f)}</div>' for f in folders) or \
            f'<div style="color:{GREY}; font-size:12px;">(none)</div>'
        html.append('<div style="font-size:13px; font-weight:bold; margin:0 0 4px;">Watched folders</div>'
                    f'<div style="padding:8px 10px; background:#fafafa; border:1px solid #e5e7eb; '
                    f'border-radius:4px;">{items}</div>')
    html.append("</div>")
    return "".join(html)


def _user_counts(reports):
    """How many PROJECTS users (email-named owner folders) are affected per
    run-summary category. 'warned' = users who got a warning email this run."""
    owners = [r for r in reports if r.get("owner_email")]

    def n(pred):
        return len({r["owner_email"].lower() for r in owners if pred(r)})

    def notices(r, prefix):
        return any(line.startswith(prefix) for line, _ in r.get("owner_notices") or [])

    return {
        "due": n(lambda r: r.get("due_count", 0) > 0),
        "deleted": n(lambda r: r.get("deleted_count", 0) > 0),
        "failed": n(lambda r: r.get("delete_failed_count", 0) > 0),
        "final": n(lambda r: r.get("final_notice_count", 0) > 0),
        "upcoming": n(lambda r: r.get("upcoming_count", 0) > 0),
        "warned": n(lambda r: notices(r, "Warning")),
    }


def _plural(n, word):
    return f"{n} {word}{'' if n == 1 else 's'}"


def _project_summary_bits(reports):
    """Processing PC figures for the run summary (empty list in Acquisition mode)."""
    if not any("project_units" in r or r.get("naming_issues") for r in reports):
        return []
    tot = lambda k: sum(r.get(k, 0) for r in reports)
    n_units = sum(len(r.get("project_units") or []) for r in reports)
    naming = sum(len(r.get("naming_issues") or []) for r in reports)
    bits = [f"PROJECT folders: {n_units}",
            f"deleted {tot('project_folders_deleted')}",
            f"final notice {tot('project_folders_final')}",
            f"warned {tot('project_folders_warned')}",
            f"upcoming {tot('project_folders_upcoming')}",
            f"kept by recent changes (older than retention) {tot('project_folders_kept_by_activity')}"]
    if tot("project_folders_failed"):
        bits.append(f"could NOT be deleted {tot('project_folders_failed')}")
    bits.append(f"file issues {naming}")
    return bits


def build_summary_text(reports, max_age_days, system_name="", delete_outside_projects=None, min_kb=0,
                       dry_run=False, rule=None):
    total_due_count = sum(r["due_count"] for r in reports)
    total_due_size = sum(r["due_size"] for r in reports)
    total_final_notice_count = sum(r.get("final_notice_count", 0) for r in reports)
    total_final_notice_size = sum(r.get("final_notice_size", 0) for r in reports)
    total_upcoming_count = sum(r["upcoming_count"] for r in reports)
    total_upcoming_size = sum(r["upcoming_size"] for r in reports)
    total_deleted_count = sum(r["deleted_count"] for r in reports)
    total_deleted_size = sum(r["deleted_size"] for r in reports)
    total_delete_failed = sum(r.get("delete_failed_count", 0) for r in reports)
    total_removed_folders = sum(r.get("removed_folders_count", 0) for r in reports)
    total_failed_folders = sum(r.get("removed_folders_failed_count", 0) for r in reports)

    uc = _user_counts(reports)
    header = f"CLEANUP RUN SUMMARY - {system_name}" if system_name else "CLEANUP RUN SUMMARY"
    lines = [
        "=" * 60,
        header,
        "=" * 60,
        f"Folders/entities scanned: {len(reports)}",
        (f"Rule: {rule}" if rule else f"Deletion age threshold: {max_age_days} days"),
        "",
        (f"Due now (a real run would delete):   {total_due_count} file(s), {_bytes_fmt(total_due_size)}, "
         f"{_plural(uc['due'], 'user')}"
         if dry_run else
         f"Deleted this run:                     {total_deleted_count} file(s), {_bytes_fmt(total_deleted_size)}, "
         f"{_plural(uc['deleted'], 'user')}"),
        f"Final notice sent, never warned before (holds, deletes next run): "
        f"{total_final_notice_count} file(s), {_bytes_fmt(total_final_notice_size)}, {_plural(uc['final'], 'user')}",
        f"Upcoming (within warning window):    {total_upcoming_count} file(s), {_bytes_fmt(total_upcoming_size)}, "
        f"{_plural(uc['upcoming'], 'user')} ({uc['warned']} warned this run)",
        f"Empty subfolders removed:             {total_removed_folders}",
    ]
    if delete_outside_projects is not None:
        lines.insert(5, "Deletion outside PROJECTS folders:    "
                        + ("ENABLED" if delete_outside_projects else "disabled (report only)"))
    outside_count = sum(r.get("outside_projects_overdue_count", 0) for r in reports)
    if outside_count:
        outside_size = sum(r.get("outside_projects_overdue_size", 0) for r in reports)
        lines.append(f"Outside PROJECTS, past threshold, NOT deleted: {outside_count} file(s), "
                     f"{_bytes_fmt(outside_size)}")
    if total_delete_failed:
        failed_size = sum(r.get("delete_failed_size", 0) for r in reports)
        lines.append(f"Files could NOT be deleted:           {total_delete_failed} file(s), "
                     f"{_bytes_fmt(failed_size)}, {_plural(uc['failed'], 'user')}  (permissions? see the list below and the log — will retry next run)")
    if total_failed_folders:
        lines.append(f"Empty subfolders could NOT be removed:{total_failed_folders:>5}  "
                      f"(see log for which folders and why)")
    bits = _project_summary_bits(reports)
    if bits:
        lines.append(bits[0] + " — " + ", ".join(bits[1:]))
        issues = sorted((n for r in reports for n in r.get("naming_issues") or []),
                        key=lambda n: _natural_key(n["path"]))
        for n in issues[:NAMING_LIST_MAX]:
            lines.append(f"  FILE ISSUE: {n['path']}")
        if len(issues) > NAMING_LIST_MAX:
            lines.append(f"  \u2026 and {len(issues) - NAMING_LIST_MAX} more file issue(s)")
    lines.append("")

    active = _table_rows(reports, dry_run)
    col = "due" if dry_run else "deleted"
    if active:
        lines.append("By folder (largest impact first" + (f"; files >= {min_kb} KB" if min_kb else "") + "):")
        for r, (dn, ds, fn_, fs, un, us) in active[:25]:
            lines.append(
                f"  {r['name']:<40}  {col}: {dn:>4} ({_bytes_fmt(ds):>9})   "
                f"notice: {fn_:>4} ({_bytes_fmt(fs):>9})   "
                f"upcoming: {un:>4} ({_bytes_fmt(us):>9})"
            )
        if len(active) > 25:
            lines.append(f"  ... and {len(active) - 25} more folder(s) with pending files")
    else:
        lines.append("No folders currently have files due or upcoming for deletion.")

    return "\n".join(lines)


def _tool_dir():
    """
    Folder the Cleanup tool itself lives in: where this .py script sits when
    run normally, or where the frozen .exe sits when packaged (e.g. via
    PyInstaller, which sets sys.frozen and points sys.executable at the .exe
    rather than a bundled interpreter). Exported summaries go in a Logs
    subfolder next to it.
    """
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    try:
        return Path(__file__).resolve().parent
    except NameError:
        return Path.cwd()


def export_run_log(text, dry_run=False, base_dir=None):
    """
    Writes `text` to <tool_dir>/Logs/summary_<YYYY-MM-DD_HH-MM-SS>.txt
    (summary_dryrun_... for a preview run), creating the Logs subfolder if
    it doesn't exist yet. `text` is the full run transcript — everything
    that was logged during the run, not just the final summary block — so
    the file matches what you'd see in the Log window. Returns the path
    written, or None if the write failed (e.g. a read-only install
    location) — never raises, since a failed export shouldn't abort or
    crash an otherwise-successful run.
    """
    base_dir = Path(base_dir) if base_dir else _tool_dir()
    logs_dir = base_dir / "Logs"
    stamp = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
    prefix = "summary_dryrun" if dry_run else "summary"
    out_path = logs_dir / f"{prefix}_{stamp}.txt"
    try:
        logs_dir.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text, encoding="utf-8")
    except OSError:
        return None
    return out_path


MIN_SCHEDULE_INTERVAL_MINUTES = 5


def schedule_interval_minutes(cfg):
    """None for the normal once-a-day schedule; otherwise the repeat interval
    in minutes ("every N minutes/hours" — mainly for testing)."""
    if cfg.get("schedule_mode", "daily") != "interval":
        return None
    try:
        n = int(cfg.get("schedule_interval", 30))
    except (TypeError, ValueError):
        n = 30
    if cfg.get("schedule_interval_unit", "minutes") == "hours":
        n *= 60
    return max(MIN_SCHEDULE_INTERVAL_MINUTES, n)


def describe_schedule(scan_time, interval_minutes):
    if interval_minutes is None:
        return f"daily at {scan_time}"
    if interval_minutes % 60 == 0:
        return f"every {interval_minutes // 60} h"
    return f"every {interval_minutes} min"


def notify_min_kb(cfg):
    """The small-file limit in KB actually in effect: 0 (include every file)
    when the "Ignore files smaller than …" checkbox is off."""
    if not cfg.get("notify_min_enabled", True):
        return 0
    try:
        return max(0, int(cfg.get("notify_min_file_size_kb", 50)))
    except (TypeError, ValueError):
        return 50


def resolve_scheduled_run(cfg):
    """
    For unattended entry points (--run, background loop): if "scheduled_dry_run"
    is on, returns a config with emails forced on and a dry_run=True flag, so
    the run notifies but never deletes. Otherwise returns (cfg, False) unchanged.
    """
    if cfg.get("scheduled_dry_run", False):
        scheduled_cfg = dict(cfg)
        scheduled_cfg["dry_run_sends_email"] = True
        return scheduled_cfg, True
    return cfg, False


RUN_LOCK_PATH = Path.home() / ".file_cleanup_run.lock"
SMTP_TIMEOUT_SECONDS = 60

# Output of scheduled runs, per platform — followed live by an open window.
SCHEDULED_POLL_MS = 1500
SCHEDULED_QUIET_SECONDS = 4  # no new lines + no lock for this long = run finished


SCHEDULED_LOG_PATHS = [
    BACKGROUND_LOG_PATH,  # Windows background service
    LAUNCHD_LOG_PATH,     # macOS launchd job
    SYSTEMD_LOG_PATH,     # Linux systemd timer
]


def run_lock_holder():
    """PID of the process currently holding the run lock, or None."""
    try:
        pid = int(RUN_LOCK_PATH.read_text().split()[0])
    except (OSError, ValueError, IndexError):
        return None
    return pid if _pid_alive(pid) else None
RUN_LOCK_STALE_HOURS = 12


def _acquire_run_lock():
    return _acquire_pid_lock(RUN_LOCK_PATH, RUN_LOCK_STALE_HOURS)


def _boot_time():
    """When this computer last started (epoch seconds), or None if unknown.
    A lock file older than that belongs to a process from before a restart —
    its PID may since have been reused by an unrelated program."""
    try:
        if sys.platform.startswith("linux"):
            with open("/proc/stat") as f:
                for line in f:
                    if line.startswith("btime "):
                        return float(line.split()[1])
        elif sys.platform == "darwin":
            out = subprocess.run(["sysctl", "-n", "kern.boottime"], capture_output=True,
                                 text=True, timeout=5).stdout
            m_ = re.search(r"sec\s*=\s*(\d+)", out)
            if m_:
                return float(m_.group(1))
        elif sys.platform == "win32":
            import ctypes
            ctypes.windll.kernel32.GetTickCount64.restype = ctypes.c_ulonglong
            return time.time() - ctypes.windll.kernel32.GetTickCount64() / 1000.0
    except Exception:
        pass
    return None


def _acquire_pid_lock(lock_path, stale_hours=None):
    """
    Makes sure only one cleanup run happens at a time — e.g. the scheduled
    launchd/systemd/background run and a manual "Run Now" in the GUI, which
    would otherwise both read the same notification history, send the same
    emails twice and overwrite each other's saved history. Returns True if
    the lock was acquired. A lock left behind by a crashed run is ignored
    once its process is gone or it is older than RUN_LOCK_STALE_HOURS.
    """
    for _ in range(2):
        try:
            fd = os.open(str(lock_path), os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
            with os.fdopen(fd, "w") as f:
                f.write(f"{os.getpid()} {datetime.now().isoformat()}\n")
            return True
        except FileExistsError:
            stale = False
            try:
                pid = int(lock_path.read_text().split()[0])
                lock_mtime = lock_path.stat().st_mtime
                age_h = (datetime.now().timestamp() - lock_mtime) / 3600
                boot = _boot_time()
                if boot is not None and lock_mtime < boot - 60:
                    stale = True  # left over from before a restart
                elif stale_hours is not None and age_h > stale_hours:
                    stale = True
                else:
                    stale = not _pid_alive(pid)
            except (OSError, ValueError, IndexError):
                stale = True
            if not stale:
                return False
            try:
                lock_path.unlink()
            except OSError:
                return False
        except OSError:
            return True  # can't create lock files here at all — don't block the run
    return False


def _pid_alive(pid):
    """True if a process with this id is still running."""
    if sys.platform == "win32":
        # NOT os.kill(pid, 0) — on Windows signal 0 is CTRL_C_EVENT.
        import ctypes
        PROCESS_QUERY_LIMITED_INFORMATION, STILL_ACTIVE = 0x1000, 259
        k32 = ctypes.windll.kernel32
        handle = k32.OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, False, pid)
        if not handle:
            return False
        try:
            code = ctypes.c_ulong()
            return bool(k32.GetExitCodeProcess(handle, ctypes.byref(code))) and code.value == STILL_ACTIVE
        finally:
            k32.CloseHandle(handle)
    try:
        os.kill(pid, 0)  # signal 0 on POSIX: only checks that the process exists
    except ProcessLookupError:
        return False
    except PermissionError:
        return True  # exists, owned by someone else
    return True


def _release_run_lock():
    _release_pid_lock(RUN_LOCK_PATH)


def _release_pid_lock(lock_path):
    try:
        if lock_path.exists() and lock_path.read_text().split()[0] == str(os.getpid()):
            lock_path.unlink()
    except (OSError, IndexError):
        pass


def _unreadable_folders(cfg):
    """Watched folders that don't exist or can't be listed (unmounted drive,
    network share offline, missing macOS Full Disk Access, ...). A scan would
    otherwise silently skip them and report nothing."""
    problems = []
    for folder in cfg.get("folders", []):
        p = Path(folder)
        if not p.exists():
            problems.append(f"{folder} — not found (drive/share not mounted?)")
            continue
        try:
            with os.scandir(p) as it:
                next(it, None)
        except OSError as e:
            hint = (" — on macOS, give the Python used for scheduled runs Full Disk Access "
                    "(System Settings > Privacy & Security)") if sys.platform == "darwin" else ""
            problems.append(f"{folder} — cannot be read ({e.strerror or e}){hint}")
    return problems


def run_cleanup(cfg, log=print, results_log=None, dry_run=False, label_as_test=True, progress_callback=None,
                 auto_export=True):
    """Runs one cleanup pass (see _run_cleanup_unlocked). Runs that can change
    anything — real runs, and scheduled dry runs (they save the notification
    history) — never overlap: if another one is in progress, this one is
    skipped. Read-only previews don't take the lock, so a Preview in the
    window never blocks (and makes skip) a scheduled run."""
    send_emails = (not dry_run) or bool(cfg.get("dry_run_sends_email", False))
    changes_something = (not dry_run) or (send_emails and not label_as_test)
    if not changes_something:
        return _run_cleanup_unlocked(cfg, log, results_log, dry_run, label_as_test, progress_callback,
                                     auto_export)
    empty = {
        "status_trees": {}, "owner_status_trees": {}, "folder_trees_by_entity": [],
        "reports": [], "max_age_days": int(cfg.get("max_age_days", 42)),
        "system_name": cfg.get("system_name", ""),
    }
    if not _acquire_run_lock():
        log(f"Another cleanup run is already in progress (lock file {RUN_LOCK_PATH}). Skipping this run.")
        return empty
    try:
        return _run_cleanup_unlocked(cfg, log, results_log, dry_run, label_as_test, progress_callback,
                                     auto_export)
    finally:
        _release_run_lock()


# --------------------------------------------------------------------------
# How often the admin gets the run summary
# --------------------------------------------------------------------------
ADMIN_SUMMARY_MODES = ("every_run", "news", "weekly")
PREVIEW_EMAIL_LABELS = {
    "none": "no emails",
    "admin": "admin emails only",
    "all": "admin and user emails (test delivery)",
}
ADMIN_SUMMARY_MODE_LABELS = {
    "every_run": "after every run",
    "news": "only when something happened",
    "weekly": "once a week (problems right away)",
}
WEEKDAY_NAMES = ("Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday")
ADMIN_PENDING_PATH = Path.home() / ".file_cleanup_admin_pending.json"
ADMIN_PENDING_MAX_EVENTS = 2000


def _run_problems(reports, unreadable):
    """Things the admin should hear about right away, whatever the mode."""
    out = []
    if unreadable:
        out.append(f"{len(unreadable)} watched folder(s) not reachable")
    failed = sum(r.get("delete_failed_count", 0) for r in reports)
    if failed:
        out.append(f"{failed} file(s) could not be deleted")
    if sum(r.get("removed_folders_failed_count", 0) for r in reports):
        out.append("empty subfolders could not be removed")
    if any("email FAILED" in line for r in reports for line, _ in r.get("owner_notices") or []):
        out.append("a notification email could not be sent")
    return out


def _run_events(reports, now):
    """What happened this run, one line per user/folder notice — collected
    for the weekly summary ('since the last summary')."""
    day = now.strftime("%Y-%m-%d")
    ev = []
    for r in reports:
        who = r.get("owner_email") or r.get("name", "")
        for line, _ in r.get("owner_notices") or []:
            ev.append({"date": day, "who": who, "line": line})
        if not r.get("owner_email") and not r.get("owner_notices") and r.get("deleted_count"):
            ev.append({"date": day, "who": who, "line": f"Deleted: {r['deleted_count']} file(s) "
                                                        f"({_bytes_fmt(r.get('deleted_size', 0))})"})
        if r.get("naming_only") and any(n.get("due_reminder") for n in r.get("naming_issues") or []):
            ev.append({"date": day, "who": who, "line": "File issue(s) directly in a PROJECTS folder"})
    return ev


def _load_admin_pending():
    try:
        with open(ADMIN_PENDING_PATH, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            data.setdefault("events", [])
            return data
    except (OSError, json.JSONDecodeError):
        pass
    return {"events": [], "last_weekly": None}


def _save_admin_pending(data):
    data["events"] = data.get("events", [])[-ADMIN_PENDING_MAX_EVENTS:]
    try:
        _atomic_write_json(ADMIN_PENDING_PATH, data)
    except OSError:
        pass


def _weekly_due(cfg, pending, now):
    today = now.date()
    try:
        weekday = int(cfg.get("admin_summary_weekday", 0)) % 7
    except (TypeError, ValueError):
        weekday = 0
    last = pending.get("last_weekly")
    last_d = None
    if last:
        try:
            last_d = datetime.fromisoformat(last).date()
        except ValueError:
            last_d = None
    if today.weekday() == weekday and last_d != today:
        return True
    if last_d and (today - last_d).days >= 7:      # the PC was off on the chosen day
        return True
    if not last_d and pending.get("events"):       # never sent yet: at the latest after a week
        try:
            first = datetime.fromisoformat(pending["events"][0]["date"]).date()
            return (today - first).days >= 7
        except (KeyError, ValueError):
            return False
    return False


def _week_section(events, since, until):
    """(text, html) 'Since the last summary' list for the weekly email."""
    def esc(x):
        return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    head = (f"Since the last summary ({_fmt_date(since)} – {_fmt_date(until)})"
            if since else f"Until {_fmt_date(until)}")
    wrap = '<div style="font-family:Arial,Helvetica,sans-serif; font-size:14px; color:#222; max-width:720px;">'
    if not events:
        return (f"{head}: nothing happened — no user was emailed, nothing was deleted.",
                wrap + f'<div style="margin:14px 0; font-size:13px;"><b>{esc(head)}</b><br>'
                'Nothing happened — no user was emailed, nothing was deleted.</div></div>')
    shown = events[-300:]
    text = [head + ":"]
    rows = []
    for e in shown:
        try:
            d = datetime.fromisoformat(e["date"])
            dlabel = f"{WEEKDAY_NAMES[d.weekday()][:3]} {d.day} {_MONTH_ABBR[d.month - 1]}"
        except (KeyError, ValueError):
            dlabel = e.get("date", "")
        text.append(f"  {dlabel}  {e.get('who', '')}: {e.get('line', '')}")
        rows.append(f'<tr><td style="padding:3px 8px; white-space:nowrap; color:#6b7280; vertical-align:top;">'
                    f'{esc(dlabel)}</td><td style="padding:3px 8px; vertical-align:top; {_PATH_WRAP_CSS}">'
                    f'<b>{esc(e.get("who", ""))}</b></td><td style="padding:3px 8px; font-size:12px;">{esc(e.get("line", ""))}</td></tr>')
    if len(events) > len(shown):
        text.append(f"  … and {len(events) - len(shown)} earlier event(s)")
    html = (wrap + '<div style="margin:16px 0 6px; font-size:15px; font-weight:bold;">' + esc(head) + '</div>'
            '<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
            'style="border-collapse:collapse; font-size:13px; border:1px solid #e5e7eb; margin:0 0 16px;">'
            + "".join(rows) + "</table></div>")
    return "\n".join(text), html


class _AdminSummaryGate:
    """Decides whether this run's admin summary goes out (see
    ADMIN_SUMMARY_MODES) and keeps the weekly list of events."""

    def __init__(self, cfg, reports, unreadable, now, persist):
        self.mode = cfg.get("admin_summary_mode", "news")
        if self.mode not in ADMIN_SUMMARY_MODES:
            self.mode = "news"
        self.persist = persist
        self.now = now
        self.events = _run_events(reports, now)
        self.problems = _run_problems(reports, unreadable)
        self.pending = _load_admin_pending() if self.mode == "weekly" else {"events": []}
        self.week_text = self.week_html = None
        self.subject_extra = ""
        if self.mode == "every_run" or cfg.get("_initial_cleanup"):
            self.send, self.reason = True, "every run"
        elif self.mode == "news":
            self.send = bool(self.events or self.problems)
            self.reason = "something happened" if self.send else "nothing new this run"
        else:
            if _weekly_due(cfg, self.pending, now):
                self.send, self.reason = True, "weekly summary"
                all_ev = self.pending.get("events", []) + self.events
                last = self.pending.get("last_weekly")
                since = datetime.fromisoformat(last).date() if last else None
                self.week_text, self.week_html = _week_section(all_ev, since, now.date())
                self.subject_extra = " — weekly summary"
            elif self.problems:
                self.send, self.reason = True, "problem"
                self.subject_extra = " — problem: " + self.problems[0]
            else:
                self.send, self.reason = False, (
                    f"collected for the weekly summary ({WEEKDAY_NAMES[int(cfg.get('admin_summary_weekday', 0)) % 7]})")

    def done(self, sent):
        """Call after the send attempt (sent=False also when not sent at all)."""
        if not self.persist or self.mode != "weekly":
            return
        if sent and self.reason == "weekly summary":
            self.pending = {"events": [], "last_weekly": self.now.date().isoformat()}
        else:
            self.pending["events"] = self.pending.get("events", []) + self.events
        _save_admin_pending(self.pending)


def _run_cleanup_unlocked(cfg, log=print, results_log=None, dry_run=False, label_as_test=True,
                          progress_callback=None, auto_export=True):
    """
    results_log: where the per-entity folder-breakdown trees and the final
    CLEANUP RUN SUMMARY get displayed — separate
    from `log`, which gets everything else (scan progress, entity headers,
    warning/deletion counts, email confirmations). Defaults to `log` itself
    when not given, so headless callers (the scheduled service, --run from
    the command line) keep getting one single combined stream exactly as
    before; the GUI passes a second callback here to route that content
    into its own "Results" tab instead. Either way, both land in the same
    exported transcript file — this only affects where they're displayed.

    auto_export: whether the run transcript is automatically saved to
    Logs\\summary_*.txt at the end of this run. Left True for headless
    callers since they have no button to click and this is their only
    persistent record. The GUI passes False for interactive runs — there,
    exporting the log is a manual "Export as Text" button on the Log tab
    instead (matching the Visualization tab's own manual export), so
    nothing is written unless the user asks for it.

    Returns a dict: status_trees (for the Visualization tab), owner_status_trees
    ({owner email: {folder: _FolderNode}} — the same trees split out per
    PROJECTS owner, for the Visualization tab's user selector),
    folder_trees_by_entity (for regenerating the Results tab's
    per-entity folder breakdowns at a different
    "subfolders per level" without rescanning), and reports/max_age_days/
    system_name (for rebuilding the summary text the same way). Empty/default
    values throughout if there was nothing to scan.
    """
    set_upcoming_days(cfg)  # colour labels follow the first warning
    if cfg.get("_initial_cleanup"):
        log("INITIAL CLEANUP: data past the retention period in email-named user folders is deleted now, "
            "without warnings or final notice." + (" (Preview \u2014 nothing is deleted.)" if dry_run else ""))
    for dropped in dropped_watched_folders(cfg):
        log(f"NOTE: watched folder ignored: {dropped} — listed twice or inside another watched folder")
    entities = discover_entities(cfg)
    if not entities:
        log("No folders or PROJECTS roots configured. Nothing to do.")
        return {
            "status_trees": {}, "owner_status_trees": {}, "folder_trees_by_entity": [],
            "reports": [], "max_age_days": int(cfg.get("max_age_days", 42)),
            "system_name": cfg.get("system_name", ""),
        }

    # Every log()/results_log() call from here on also lands in log_lines, so
    # the exported file below is the full run transcript (scan header,
    # per-entity folder breakdown, final-notice/deletion lines, the summary)
    # — not just whichever piece happened to go to the on-screen Log tab.
    log_lines = []

    def captured_log(msg):
        log_lines.append(str(msg))
        log(msg)

    # Whether the caller genuinely wants results shown somewhere separate
    # from log (the GUI's split Log/Results tabs) or is just using one
    # combined stream (every headless caller, where results_log wasn't
    # given at all) — decided here, before results_log gets defaulted to
    # log below, so process_entity can tell the two apart and only repeat
    # the entity header in the former case.
    split_results = results_log is not None
    results_log = results_log or log

    def captured_results_log(msg):
        log_lines.append(str(msg))
        results_log(msg)

    max_age_days = int(cfg["max_age_days"])
    warning_offsets = sorted(set(int(d) for d in cfg.get("warning_offsets_days", [])), reverse=True)
    upcoming_window = max(warning_offsets) if warning_offsets else 0
    send_emails = (not dry_run) or bool(cfg.get("dry_run_sends_email", False))
    # Preview with "admin only": users get nothing, the admin gets the
    # summary (with the PROJECTS details) as a [Data Storage TEST] email.
    admin_emails = send_emails or bool(dry_run and label_as_test and cfg.get("dry_run_admin_email", False))
    # Real runs save the notification history. So does "scheduled dry-run
    # mode" (a dry run that isn't labelled as a test but sends real emails):
    # it notifies users for real, just never deletes — without saving, every
    # scheduled day would resend the same warnings. Manual Previews never save.
    persist_state = (not dry_run) or (send_emails and not label_as_test)

    state = load_state()
    running_state = dict(state)
    reports = []
    global_status_trees = {}
    owner_status_trees = {}
    folder_trees_by_entity = []
    excluded_reports = []
    total_entities = len(entities)

    unreadable = _unreadable_folders(cfg)
    for problem in unreadable:
        captured_log(f"ERROR: watched folder skipped: {problem}")
    if cfg.get("delete_outside_projects", False):
        captured_log("WARNING: deletion OUTSIDE PROJECTS folders is ENABLED — old files anywhere in the "
                     "General folders will be deleted, not just inside PROJECTS folders.")
    else:
        captured_log("Deletion is limited to PROJECTS folders; files elsewhere in the General folders "
                     "are only reported.")
    captured_log(f"Mode: {retention_description(cfg)}.")
    captured_log(f"Scanning {total_entities} folder-entities "
                 f"(deletion age: {max_age_days} days, warnings at: {warning_offsets or 'none'} days before)...")

    # 1) scan everything (different drives at the same time), 2) then notify /
    #    delete entity by entity in the usual order, from those scan results
    scan_results = prescan_entities(
        entities, cfg, max_age_days, warning_offsets, upcoming_window, state,
        log=captured_log, progress_callback=progress_callback,
    )

    for i, entity in enumerate(entities, start=1):
        if progress_callback:
            progress_callback(i - 1, total_entities, entity["name"])
        if entity.get("excluded"):
            ex_report, ex_trees = process_excluded_entity(entity, log=captured_log)
            excluded_reports.append(ex_report)
            global_status_trees.update(ex_trees)
            owner_status_trees[entity["name"]] = ex_trees
            if progress_callback:
                progress_callback(i, total_entities, entity["name"])
            continue
        if entity.get("naming_only"):
            report, new_state_part, status_trees, folder_trees, folders = process_naming_only_entity(
                entity, cfg, state, captured_log, dry_run, admin_emails, label_as_test,
            )
        elif entity.get("project_mode"):
            report, new_state_part, status_trees, folder_trees, folders = process_project_entity(
                entity, cfg, state, captured_log, dry_run, send_emails, label_as_test,
                results_log=captured_results_log, split_results=split_results,
                scan_result=scan_results[i - 1],
            )
        else:
            report, new_state_part, status_trees, folder_trees, folders = process_entity(
                entity, cfg, max_age_days, warning_offsets, upcoming_window, state, captured_log, dry_run,
                send_emails, label_as_test, results_log=captured_results_log, split_results=split_results,
                scan_result=scan_results[i - 1],
            )
        for key, value in new_state_part.items():
            if value is None:
                running_state.pop(key, None)  # report-only entity: keep no warning history
            else:
                running_state[key] = value
        reports.append(report)
        global_status_trees.update(status_trees)
        if entity["email"]:
            owner_status_trees.setdefault(entity["email"], {}).update(status_trees)
        folder_trees_by_entity.append((entity["name"], folders, folder_trees))
        if persist_state:
            # Saved after every folder/entity, not just once at the end, so a crash or
            # power loss mid-run only loses progress for the entity in flight — everything
            # already processed stays recorded (and each write is itself crash-safe).
            save_state(running_state)
        if progress_callback:
            progress_callback(i, total_entities, entity["name"])

    if persist_state:
        captured_log("State file updated.")

    system_name = cfg.get("system_name", "")

    # --- admin emails: the run summary and the PROJECTS details go out as ONE
    # email (summary first, per-user details appended). Only when the summary
    # itself is switched off is the PROJECTS part still sent on its own — and
    # then only if something new happened this run.
    admin_to = cfg.get("mail_to", "").strip()
    digest_on = bool(cfg.get("cc_admin_on_project_emails", True) and admin_to)
    summary_on = bool(cfg.get("send_admin_summary", True) and admin_to)
    merge_digest = bool(admin_emails and digest_on and summary_on)
    digest_section = None
    if merge_digest:
        digest_section = build_admin_digest(reports, int(cfg.get("folder_tree_max_children", 5)), system_name,
                                            require_news=False, as_section=True,
                                            min_kb=notify_min_kb(cfg), dry_run=dry_run)
    elif admin_emails and digest_on:
        digest = build_admin_digest(reports, int(cfg.get("folder_tree_max_children", 5)), system_name)
        if digest:
            text_body, html_body, n_owners, n_unassigned = digest
            tag = _subject_tag("[Cleanup TEST]" if (dry_run and label_as_test) else "[Cleanup]", system_name)
            counts = [f"{n_owners} user(s)"] if n_owners else []
            if n_unassigned:
                counts.append(f"{n_unassigned} unassigned folder(s)")
            notif_path = export_owner_notification_html("admin", "digest", html_body, dry_run=dry_run)
            if notif_path:
                captured_log(f"Admin digest HTML exported to {notif_path}")
            try:
                dispatch_email(cfg, subject=f"{tag} PROJECTS notifications — {', '.join(counts)}",
                               body=text_body, html_body=html_body)
                captured_log(f"Admin digest of PROJECTS notifications sent ({', '.join(counts)}).")
            except Exception as e:
                captured_log(f"WARNING: failed to send admin digest of PROJECTS notifications: {e}")
    summary_text = build_summary_text(reports, max_age_days, system_name,
                                      bool(cfg.get("delete_outside_projects", False)),
                                      min_kb=notify_min_kb(cfg), dry_run=dry_run,
                                      rule=retention_description(cfg))
    if unreadable:
        summary_text = ("!! WATCHED FOLDER(S) SKIPPED — NOT SCANNED THIS RUN:\n"
                        + "\n".join(f"   {u}" for u in unreadable) + "\n\n" + summary_text)
    if excluded_reports:
        summary_text += "\n\n" + _excluded_section_text(excluded_reports)
    captured_results_log(summary_text)
    summary_html = build_summary_html(
        reports, max_age_days, system_name, bool(cfg.get("delete_outside_projects", False)),
        dry_run=dry_run, unreadable=unreadable,
        digest_enabled=bool(digest_on and not merge_digest),
        min_kb=notify_min_kb(cfg), rule=retention_description(cfg), details_below=bool(digest_section),
    ) + _excluded_section_html(excluded_reports)
    # one combined admin email: summary + PROJECTS details
    summary_body = f"{ADMIN_GREETING}\n\n{summary_text}"
    summary_subject_extra = " \u2014 initial cleanup" if cfg.get("_initial_cleanup") else ""
    if digest_section:
        d_text, d_html, _n_own, _n_un, _news = digest_section
        summary_body += "\n\n" + d_text
        summary_html = summary_html + d_html
        # only users who actually got an email — failed deletions, dry-run "due"
        # notes and "kept (changed)" notes are for the admin only
        notified = sum(1 for r in reports if r.get("owner_email") and any(
            not line.startswith(("Could NOT", "Due for deletion", "Kept (changed"))
            and "user not emailed" not in line
            for line, _ in r.get("owner_notices") or []))
        if notified:
            summary_subject_extra += f" \u2014 {notified} user(s) notified"
    # every run keeps a copy of its summary in the Logs folder — whether or not
    # an email goes out (see "Send the run summary")
    p_ = export_owner_notification_html("admin", "summary", summary_html, dry_run=dry_run)
    if p_:
        captured_log(f"Run summary saved to {p_}")

    def _send_gated_summary(title):
        """Run summary for real runs and scheduled dry runs, sent according to
        "Send the run summary" (every run / only when something happened /
        weekly with problems right away)."""
        gate = _AdminSummaryGate(cfg, reports, unreadable, datetime.now(), persist=True)
        if not gate.send:
            captured_log(f"Admin summary not sent \u2014 {gate.reason}.")
            gate.done(False)
            return
        body, html_ = summary_body, summary_html
        if gate.week_html:
            body = f"{summary_body}\n\n{gate.week_text}"
            # the week's list right after the status tiles/table, before the PROJECTS details
            if digest_section:
                d_html = digest_section[1]
                html_ = summary_html[:len(summary_html) - len(d_html)] + gate.week_html + d_html
            else:
                html_ = summary_html + gate.week_html
        try:
            dispatch_email(cfg, subject=_subject_tag("[Cleanup]", system_name) + title + gate.subject_extra
                           + summary_subject_extra, body=body, html_body=html_)
            captured_log(f"Admin summary email sent ({gate.reason}).")
            gate.done(True)
        except Exception as e:
            captured_log(f"WARNING: failed to send admin summary email: {e}")
            gate.done(False)

    if dry_run:
        if admin_emails and label_as_test:
            if send_emails:
                log("\n(Dry run — no files deleted, state unchanged. Warning/summary emails WERE "
                    "sent for testing delivery — they don't count toward warning history, so the "
                    "real email will still go out on the actual run too.)")
            else:
                log("\n(Dry run — no files deleted, state unchanged. Only the admin emails were "
                    "sent, as [Data Storage TEST]; no user got an email.)")
            if cfg.get("send_admin_summary", True) and cfg.get("mail_to", "").strip():
                try:
                    dispatch_email(cfg, subject=_subject_tag("[Cleanup TEST]", system_name) + " Run summary"
                                   + summary_subject_extra, body=summary_body, html_body=summary_html)
                    log("Admin summary test email sent.")
                except Exception as e:
                    log(f"WARNING: failed to send admin summary test email: {e}")
        elif send_emails:
            log("\n(Scheduled dry-run mode — warning/summary emails sent as usual, "
                "deletion skipped by configuration.)")
            if cfg.get("send_admin_summary", True) and cfg.get("mail_to", "").strip():
                _send_gated_summary(" Run summary (dry-run mode — no files deleted)")
        else:
            log("\n(Dry run — no emails sent, no files deleted, state unchanged.)")
    elif cfg.get("send_admin_summary", True) and cfg.get("mail_to", "").strip():
        _send_gated_summary(" Run summary")

    if auto_export:
        exported_path = export_run_log("\n".join(log_lines), dry_run=dry_run)
        if exported_path:
            log(f"Summary exported to {exported_path}")
        else:
            log("WARNING: could not write summary export file to the Logs folder "
                "(check permissions next to the Cleanup tool).")

    if send_emails and cfg.get("queue_emails_instead_of_sending", False):
        log("Note: \"Queue emails instead of sending\" is on \u2014 the emails above were QUEUED, not sent. "
            "Send them with \"Send Queue Now\" (Email tab) or --send-mail-queue.")

    return {
        "status_trees": global_status_trees,
        "owner_status_trees": owner_status_trees,
        "folder_trees_by_entity": folder_trees_by_entity,
        "reports": reports,
        "excluded_reports": excluded_reports,
        "max_age_days": max_age_days,
        "system_name": system_name,
        "retention_rule": retention_description(cfg),
        "delete_outside_projects": bool(cfg.get("delete_outside_projects", False)),
        "notify_min_kb": notify_min_kb(cfg),
        "dry_run": bool(dry_run),
    }


# --------------------------------------------------------------------------
# Background service mode (Windows)
# --------------------------------------------------------------------------

def background_log(msg):
    line = f"{datetime.now():%Y-%m-%d %H:%M:%S}  {msg}"
    try:
        print(line)
    except Exception:
        pass  # console output is optional; never let it abort a run (the log file below is what counts)
    try:
        with open(BACKGROUND_LOG_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass


def _make_tray_image():
    img = Image.new("RGB", (64, 64), "white")
    d = ImageDraw.Draw(img)
    d.rectangle((8, 8, 56, 56), fill="#2b6cb0")
    return img


def _start_tray(root):
    def on_open(icon, item):
        # Opens the normal settings window as its own program (the service
        # itself has no settings window — its hidden Tk root is empty).
        subprocess.Popen([sys.executable, str(Path(__file__).resolve())], close_fds=True)

    def on_quit(icon, item):
        icon.stop()
        root.after(0, root.destroy)

    icon = pystray.Icon(
        "file_cleanup",
        _make_tray_image(),
        "PoL CleanUp (background)",
        menu=pystray.Menu(
            pystray.MenuItem("Open settings", on_open),
            pystray.MenuItem("Quit", on_quit),
        ),
    )
    threading.Thread(target=icon.run, daemon=True).start()


def run_background(_initial_cfg):
    # Only one background service per user: a second one (e.g. started by
    # "Save Settings" while the login-started one is running) just exits.
    if not _acquire_pid_lock(BACKGROUND_LOCK_PATH):
        background_log("Background service already running — this second instance exits.")
        return
    import atexit
    atexit.register(_release_pid_lock, BACKGROUND_LOCK_PATH)

    root = tk.Tk()
    root.title("Folder Cleanup (background)")
    root.withdraw()

    # Only a service that was started via the run-at-login registration
    # stops itself when that registration is removed — one started by hand
    # (or by Task Scheduler) keeps running.
    registered_at_start = winreg is not None and is_startup_enabled()

    def check_schedule():
        # Unticking "Run automatically ... at Windows login" (and saving)
        # also stops the service that's already running, within a minute.
        if registered_at_start and not is_startup_enabled():
            background_log("Run-at-login was disabled — background service stopping.")
            root.destroy()
            return
        cfg_now = load_config()
        now = datetime.now()
        today_str = now.strftime("%Y-%m-%d")
        sched_state = load_schedule_state()
        try:
            target_h, target_m = (int(x) for x in cfg_now.get("scan_time", "07:00").split(":"))
        except ValueError:
            target_h, target_m = 7, 0
        target_reached = (now.hour, now.minute) >= (target_h, target_m)
        interval = schedule_interval_minutes(cfg_now)
        if interval:
            try:
                last_ts = datetime.fromisoformat(sched_state.get("last_run_at", ""))
                due = (now - last_ts).total_seconds() >= interval * 60
            except ValueError:
                due = True
        else:
            due = sched_state.get("last_run_date") != today_str and target_reached

        if due:
            if cfg_now.get("paused", False):
                background_log("Scheduled scan skipped: tool is paused.")
            else:
                background_log("Scheduled scan starting ("
                               + describe_schedule(f"{target_h:02d}:{target_m:02d}", interval) + ").")
                try:
                    run_cfg, dry = resolve_scheduled_run(cfg_now)
                    run_cleanup(run_cfg, log=background_log, dry_run=dry, label_as_test=False)
                except Exception as e:
                    background_log(f"ERROR during scheduled run: {e}")
            sched_state["last_run_date"] = today_str
            sched_state["last_run_at"] = now.isoformat(timespec="seconds")
            save_schedule_state(sched_state)

        root.after(60_000, check_schedule)

    background_log("Background service started.")
    check_schedule()

    if TRAY_AVAILABLE:
        _start_tray(root)
    else:
        background_log("pystray/pillow not installed — running without a tray icon.")

    root.mainloop()


# --------------------------------------------------------------------------
# GUI
# --------------------------------------------------------------------------

# --- Styling of the Log and Results text (plain text, colored in the window) ---
_LOG_EMAIL_RE = re.compile(r"[A-Za-z0-9_.+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}")
_LOG_PARENPATH_RE = re.compile(r"\((?:/|[A-Za-z]:\\)[^)]*\)")
_LOG_TREE_RE = re.compile(r"^(\s+)(.+?)(  \u2014  )(.+)$")
_LOG_KV_RE = re.compile(r"^([A-Z][^:]{3,70}):(\s+)(.+)$")
_LOG_TABLE_RE = re.compile(r"(due|notice|upcoming):\s+(\d+) \(\s*([^)]*)\)")


def style_log_line(line):
    """Returns [(start, end, tag), ...] for one line of Log/Results text:
    whole-line tags first, then inline highlights (emails, paths, values)."""
    spans = []
    n = len(line)
    stripped = line.strip()

    def whole(tag):
        spans.append((0, n, tag))

    if re.fullmatch(r"=+", stripped or "x"):
        whole("lg_sep")
    elif stripped.startswith("CLEANUP RUN SUMMARY"):
        whole("lg_title")
    elif stripped.startswith("!!") or re.match(r"\s*ERROR", line):
        whole("lg_error")
    elif "WARNING" in line:
        whole("lg_warn")
    elif re.fullmatch(r"--- .* ---", stripped):
        whole("lg_entity")
        if "(unassigned)" in line or "(loose files)" in line:
            m = re.search(r"\((unassigned|loose files)\)", line)
            spans.append((m.start(), m.end(), "lg_unassigned"))
    elif stripped.startswith(("Folder breakdown", "By folder", "Waiting")):
        whole("lg_subhead")
    elif stripped.startswith(("Scanning ", "Scan finished")):
        whole("lg_info")
    elif "final notice" in line and "already past" in line:
        whole("lg_red")
    elif re.search(r"reaching the \d+-day warning", line):
        whole("lg_orange")
    elif re.match(r"\s*Deleted \d+ of", line) or line.lstrip().startswith("Removed "):
        whole("lg_green")
    elif re.search(r"(email sent|emails? sent|notified:|sent \(\d|sent successfully|Test email sent)", line):
        whole("lg_ok")
    elif "exported to" in line or stripped.startswith(("Deletion is limited", "Outside PROJECTS folders:")):
        whole("lg_dim")
    elif stripped.startswith("(Dry run") or stripped.startswith("(Scheduled dry-run"):
        whole("lg_note")
    else:
        tree = _LOG_TREE_RE.match(line)
        kv = _LOG_KV_RE.match(line) if not tree else None
        table = list(_LOG_TABLE_RE.finditer(line))
        if table:
            name_end = table[0].start()
            spans.append((0, name_end, "lg_bold"))
            for m in table:
                count = int(m.group(2))
                tag = ("lg_dim" if count == 0 else
                       "lg_orange_b" if m.group(1) == "upcoming" else "lg_red_b")
                spans.append((m.start(), m.end(), tag))
        elif tree:
            depth = len(tree.group(1))
            name_s, name_e = tree.start(2), tree.end(2)
            spans.append((name_s, name_e, "lg_bold" if depth <= 2 else "lg_folder"))
            spans.append((tree.start(3), n, "lg_dim"))
        elif kv:
            key, value = kv.group(1), kv.group(3)
            v_s = kv.start(3)
            zero = bool(re.match(r"0( |$)", value)) or value.startswith("disabled")
            if zero:
                tag = "lg_dim"
            elif key.startswith(("Final notice", "Reached threshold", "Files could NOT")):
                tag = "lg_red_b"
            elif key.startswith("Upcoming"):
                tag = "lg_orange_b"
            elif key.startswith(("Actually deleted", "Empty subfolders removed")):
                tag = "lg_green_b"
            elif value.startswith("ENABLED"):
                tag = "lg_red_b"
            else:
                tag = "lg_bold"
            spans.append((0, kv.end(1) + 1, "lg_key"))
            spans.append((v_s, n, tag))

    path_ranges = []
    for m in _LOG_PARENPATH_RE.finditer(line):
        spans.append((m.start(), m.end(), "lg_path"))
        path_ranges.append((m.start(), m.end()))
    tree = _LOG_TREE_RE.match(line)
    if tree and re.match(r"(/|[A-Za-z]:\\)", tree.group(2)):
        path_ranges.append((tree.start(2), tree.end(2)))  # a root folder path
    for m in re.finditer(r"(?:^|\s)((?:/|[A-Za-z]:\\)\S+)", line):
        path_ranges.append((m.start(1), m.end(1)))  # e.g. "exported to /…/file.html"
    for m in _LOG_EMAIL_RE.finditer(line):
        # emails are highlighted as user names — not when they're just part of a path
        if not any(a <= m.start() and m.end() <= b for a, b in path_ranges):
            spans.append((m.start(), m.end(), "lg_email"))
    return spans


SETTINGS_PANE_WIDTH = 820   # window width with the log BELOW the tabs
LOG_PANE_WIDTH_RIGHT = 820  # log pane width when it sits to the RIGHT (the tabs then only take
                            # the width their content and the action buttons need)
MAX_WINDOW_HEIGHT = 1200   # window auto-sizes to its content, but never grows past this
MIN_WINDOW_HEIGHT = 500
MIN_LOG_PANE_HEIGHT = 150  # log always keeps at least this much room, even when capped
MIN_SETTINGS_PANE_HEIGHT = 120  # a short tab (e.g. Performance) may shrink the settings pane to this
TAB_BAR_HEIGHT_ESTIMATE = 32  # ttk.Notebook's own tab strip isn't reflected in child reqheight


class CleanupApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Folder Cleanup")
        self.geometry("820x760")  # placeholder; _build_ui sizes this to content once built
        self.minsize(600, MIN_WINDOW_HEIGHT)
        self.cfg = load_config()
        self.remember_vars = {}
        self._tab_content_frames = []
        self._tab_frame_to_content = {}
        self._tab_repaint = {}
        self._build_ui()
        self._refresh_pc_mode_ui()
        if self.cfg.get("_password_unreadable"):
            self.log("WARNING: the saved SMTP password is stored in the system credential store, but this "
                     f"Python ({sys.executable}) cannot read it (the 'keyring' package is missing or not "
                     "working here). Emails will fail until you either run the tool with the Python you "
                     "saved it with, install keyring here (pip install keyring), or re-enter the password "
                     "in the Email tab and click Save Settings.")

    def _build_ui(self):
        pad = {"padx": 8, "pady": 4}

        # --- Top/bottom split: tabs+controls (scrollable) on top, Log pinned
        # below in its own pane with a draggable sash, so its height is
        # adjustable independently of how long any tab's contents are. ---
        # The Log pane sits to the RIGHT of the tabs by default, or BELOW them
        # (button in the action bar). Both panes are children of the window
        # itself, so switching just rebuilds the PanedWindow around them.
        self._log_pos = "bottom" if self.cfg.get("log_position", "right") == "bottom" else "right"
        settings_pane = ttk.Frame(self)
        log_pane = ttk.Frame(self)
        self._settings_pane, self._log_pane = settings_pane, log_pane
        self._main_pane = None

        def _build_pane():
            old = self._main_pane
            if old is not None:
                for w in (settings_pane, log_pane):
                    try:
                        old.forget(w)
                    except tk.TclError:
                        pass
                old.destroy()
            pw = ttk.PanedWindow(self, orient="horizontal" if self._log_pos == "right" else "vertical")
            pw.pack(fill="both", expand=True)
            pw.add(settings_pane, weight=4)
            pw.add(log_pane, weight=2)
            settings_pane.lift(pw)
            log_pane.lift(pw)
            self._main_pane = pw

        _build_pane()

        # --- Tabs: General (system name, folder-tree display, watched
        # folders, age threshold), Scheduling (warning schedule + automatic
        # scheduling), Performance (scanning), Email. Action buttons and progress
        # (below) stay outside the tabs, always visible. Named main_notebook
        # (not just "notebook") because the Scheduling tab below also builds
        # its own nested Windows/Linux/macOS notebook — reusing the plain
        # name there would silently shadow this one in every closure defined
        # later in this method (a real bug this file hit once already).
        main_notebook = ttk.Notebook(settings_pane)
        main_notebook.pack(fill="both", expand=True)

        general_tab = ttk.Frame(main_notebook)
        performance_tab = ttk.Frame(main_notebook)
        schedule_tab = ttk.Frame(main_notebook)
        email_tab = ttk.Frame(main_notebook)
        main_notebook.add(general_tab, text="General")
        main_notebook.add(schedule_tab, text="Scheduling")
        main_notebook.add(performance_tab, text="Performance")
        main_notebook.add(email_tab, text="Email")
        help_tab = ttk.Frame(main_notebook)
        main_notebook.add(help_tab, text="Help")
        about_tab = ttk.Frame(main_notebook)
        main_notebook.add(about_tab, text="About")

        # `content` is reassigned as we move from one tab's section group to
        # the next below — each call gives that tab its own independent
        # scrollable area (its own canvas, scrollbar, and mouse-wheel binding).
        content = self._make_scrollable_area(general_tab)
        self._add_remember_row(content, "general")

        # --- PC mode --- (Acquisition PC / Processing PC)
        mode_frame = self._make_section(content, "Mode")
        mode_frame.pack(fill="x", **pad)
        mode_header = self.nametowidget(mode_frame.cget("labelwidget"))
        self._help_button(mode_header, "pc_mode").pack(
            side="left", padx=(6, 0), after=mode_header.winfo_children()[0]
        )
        self.pc_mode_var = tk.StringVar(value=pc_mode(self.cfg))
        self._pc_mode_shown = self.pc_mode_var.get()
        mode_row = ttk.Frame(mode_frame)
        mode_row.pack(fill="x", padx=8, pady=(8, 2))
        for m in PC_MODES:
            ttk.Radiobutton(mode_row, text=PC_MODE_LABELS[m], value=m, variable=self.pc_mode_var,
                            command=self._on_pc_mode_change).pack(side="left", padx=(0, 16))
        self.pc_mode_desc = ttk.Label(mode_frame, foreground="#555555", wraplength=540, justify="left")
        self.pc_mode_desc.pack(anchor="w", padx=8, pady=(0, 8))

        # --- System name ---
        name_row = ttk.Frame(content)
        name_row.pack(fill="x", padx=8, pady=(8, 4))
        ttk.Label(name_row, text="System name (shown in email subjects):").pack(side="left")
        self.system_name_var = tk.StringVar(value=self.cfg.get("system_name", ""))
        ttk.Entry(name_row, textvariable=self.system_name_var, width=22).pack(
            side="left", padx=(8, 0), fill="x", expand=True
        )

        # --- Folder-breakdown display options ---
        tree_row = ttk.Frame(content)
        tree_row.pack(fill="x", padx=8, pady=(0, 4))

        ttk.Label(tree_row, text="Subfolders per level:").pack(side="left")
        self.folder_tree_children_var = tk.StringVar(
            value=str(self.cfg.get("folder_tree_max_children", 5))
        )
        ttk.Spinbox(
            tree_row, from_=1, to=50, textvariable=self.folder_tree_children_var, width=4
        ).pack(side="left", padx=(4, 0))

        ttk.Label(tree_row, text="Max depth:").pack(side="left", padx=(16, 0))
        self.folder_tree_depth_var = tk.StringVar(
            value=str(self.cfg.get("folder_tree_max_depth", 3))
        )
        ttk.Spinbox(
            tree_row, from_=1, to=20, textvariable=self.folder_tree_depth_var, width=4
        ).pack(side="left", padx=(4, 0))

        # --- General folders ---
        folders_frame = self._make_section(
            content, "General folders (watched; reported to the admin)",
        )
        folders_frame.pack(fill="x", **pad)

        self.folder_listbox = tk.Listbox(folders_frame, height=5)
        self.folder_listbox.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=8)
        for folder in self.cfg["folders"]:
            self.folder_listbox.insert("end", folder)

        f_btns = ttk.Frame(folders_frame)
        f_btns.pack(side="left", fill="y", padx=8, pady=8)
        ttk.Button(f_btns, text="Add...", command=self.add_folder).pack(fill="x", pady=2)
        ttk.Button(f_btns, text="Remove", command=self.remove_folder).pack(fill="x", pady=2)

        # --- PROJECTS auto-detection --- (no roots to manage anymore: any subfolder
        # of a General folder above named "PROJECTS" is detected automatically)
        proj_frame = self._make_section(
            content,
            "PROJECTS folders (found automatically)",
        )
        proj_frame.pack(fill="x", **pad)

        # explanation lives behind a "?" in the section header (shown in the Log)
        proj_header = self.nametowidget(proj_frame.cget("labelwidget"))
        self._help_button(proj_header, "projects").pack(
            side="left", padx=(6, 0), after=proj_header.winfo_children()[0]
        )

        proj_controls = ttk.Frame(proj_frame)
        proj_controls.pack(side="top", fill="x", padx=0, pady=(0, 2))
        test_row = ttk.Frame(proj_controls)
        test_row.pack(side="top", anchor="w", padx=8, pady=(8, 4))
        ttk.Button(test_row, text="Test All Owner Emails", command=self.on_test_owner_emails).pack(side="left")
        self._help_button(test_row, "test_owner_emails").pack(side="left", padx=(4, 0))

        self.cc_admin_var = tk.BooleanVar(value=self.cfg.get("cc_admin_on_project_emails", True))
        ttk.Checkbutton(
            proj_controls, text="Report PROJECTS users to the admin (added to the run summary email)", variable=self.cc_admin_var
        ).pack(side="top", anchor="w", padx=8, pady=2)

        self.ignore_unassigned_var = tk.BooleanVar(
            value=self.cfg.get("ignore_unassigned_projects_folders", False)
        )
        ttk.Checkbutton(
            proj_controls,
            text="Ignore non-email subfolders (leave them fully untouched)",
            variable=self.ignore_unassigned_var,
        ).pack(side="top", anchor="w", padx=8, pady=2)

        # Excluded folders: never deleted or emailed, only shown to the admin
        excl_row = ttk.Frame(proj_controls)
        excl_row.pack(side="top", fill="x", padx=8, pady=(6, 2))
        excl_head = ttk.Frame(excl_row)
        excl_head.pack(side="top", anchor="w")
        ttk.Label(excl_head, text="Excluded folders \u2014 never deleted or emailed, shown in magenta "
                                  "(folder name or full path, one per line):").pack(side="left")
        self._help_button(excl_head, "excluded_folders").pack(side="left", padx=(4, 0))
        self.excluded_text = tk.Text(excl_row, height=3, width=60, wrap="none")
        self.excluded_text.pack(side="top", anchor="w", fill="x", pady=(2, 0))
        self.excluded_text.insert("1.0", "\n".join(self.cfg.get("excluded_folders", []) or []))

        # --- SAFETY: deletion outside PROJECTS folders --- off by default
        outside_row = ttk.Frame(proj_frame)
        outside_row.pack(side="top", fill="x", padx=8, pady=(0, 8))
        self.delete_outside_var = tk.BooleanVar(value=self.cfg.get("delete_outside_projects", False))
        ttk.Checkbutton(
            outside_row,
            text="Also delete old files OUTSIDE PROJECTS folders",
            variable=self.delete_outside_var,
            command=self._on_toggle_delete_outside,
        ).pack(anchor="w")
        ttk.Label(
            outside_row,
            text="Off (default): only files inside PROJECTS folders are ever deleted; "
                 "everything else in the General folders is only reported.",
            foreground="#555555", wraplength=520, justify="left",
        ).pack(anchor="w", padx=(22, 0))

        # --- Small files --- (what counts in emails and reports; always saved)
        small_frame = self._make_section(content, "Small files")
        small_frame.pack(fill="x", **pad)
        self.notify_min_enabled_var = tk.BooleanVar(value=self.cfg.get("notify_min_enabled", True))
        self.notify_min_kb_var = tk.StringVar(value=str(self.cfg.get("notify_min_file_size_kb", 50)))
        min_spin = ttk.Spinbox(small_frame, from_=1, to=1_000_000, textvariable=self.notify_min_kb_var, width=7)

        def _sync_min_spin():
            min_spin.state(["!disabled"] if self.notify_min_enabled_var.get() else ["disabled"])

        ttk.Checkbutton(small_frame, text="Ignore files smaller than", variable=self.notify_min_enabled_var,
                        command=_sync_min_spin).pack(side="left", padx=(8, 0), pady=8)
        min_spin.pack(side="left", padx=4, pady=8)
        _sync_min_spin()
        ttk.Label(small_frame, text="KB in emails and reports").pack(side="left", pady=8)
        self._help_button(small_frame, "small_files").pack(side="left", padx=(6, 0), pady=8)

        # --- Scanning performance --- (its own tab)
        content = self._make_scrollable_area(performance_tab)
        self._add_remember_row(content, "performance")
        perf_frame = self._make_section(content, "Scanning performance")
        perf_frame.pack(fill="x", **pad)
        workers_row = ttk.Frame(perf_frame)
        workers_row.pack(fill="x", padx=8, pady=(8, 2))
        ttk.Label(workers_row, text="Parallel scan workers:").pack(side="left")
        self.scan_workers_var = tk.StringVar(value=str(self.cfg.get("scan_workers", 4)))
        ttk.Spinbox(workers_row, from_=1, to=64, textvariable=self.scan_workers_var, width=6).pack(
            side="left", padx=(8, 0)
        )
        self._help_button(workers_row, "scan_workers").pack(side="left", padx=(4, 0))
        drives_row = ttk.Frame(perf_frame)
        drives_row.pack(fill="x", padx=8, pady=(2, 8))
        self.scan_drives_parallel_var = tk.BooleanVar(value=self.cfg.get("scan_drives_in_parallel", True))
        ttk.Checkbutton(
            drives_row, text="Scan different drives at the same time", variable=self.scan_drives_parallel_var,
        ).pack(side="left")
        self._help_button(drives_row, "scan_drives_parallel").pack(side="left", padx=(4, 0))

        # --- Age threshold --- (top of the Scheduling tab)
        content = self._make_scrollable_area(schedule_tab)
        self._add_remember_row(content, "scheduling")
        age_frame = self._make_section(content, "Deletion age")
        age_frame.pack(fill="x", **pad)
        age_row = ttk.Frame(age_frame)
        age_row.pack(fill="x", padx=8, pady=(8, 2))
        self.age_label = ttk.Label(age_row, text="Delete files older than (days):")
        self.age_label.pack(side="left")
        self.age_var = tk.StringVar(value=str(self.cfg["max_age_days"]))
        ttk.Spinbox(age_row, from_=1, to=3650, textvariable=self.age_var, width=8).pack(
            side="left", padx=(8, 0)
        )
        # Processing PC only: extra retention after the last change inside a PROJECT folder
        self.ext_row = ttk.Frame(age_frame)
        self.ext_row.pack(fill="x", padx=8, pady=(2, 2))
        ttk.Label(self.ext_row, text="PROJECT folder kept after its last change (days):").pack(side="left")
        self.ext_var = tk.StringVar(value=str(self.cfg.get("project_extension_days", 42)))
        self.ext_spin = ttk.Spinbox(self.ext_row, from_=1, to=3650, textvariable=self.ext_var, width=8)
        self.ext_spin.pack(side="left", padx=(8, 0))
        self.cleanup_empty_var = tk.BooleanVar(value=self.cfg.get("cleanup_empty_folders", True))
        ttk.Checkbutton(
            age_frame, text="Also remove subfolders left empty after deletion",
            variable=self.cleanup_empty_var,
        ).pack(anchor="w", padx=8, pady=(2, 8))

        # --- Warning schedule --- (below Deletion age, in the Scheduling tab)
        warn_frame = self._make_section(content, "Warning schedule (days before deletion)")
        warn_frame.pack(fill="x", **pad)

        self.warn_listbox = tk.Listbox(warn_frame, height=5, width=8)
        self.warn_listbox.pack(side="left", fill="y", padx=(8, 0), pady=8)
        for offset in sorted(set(self.cfg.get("warning_offsets_days", [])), reverse=True):
            self.warn_listbox.insert("end", str(offset))

        w_btns = ttk.Frame(warn_frame)
        w_btns.pack(side="left", fill="y", padx=8, pady=8)
        self.new_offset_var = tk.StringVar(value="7")
        ttk.Spinbox(w_btns, from_=1, to=3650, textvariable=self.new_offset_var, width=8).pack(pady=2)
        ttk.Button(w_btns, text="Add", command=self.add_offset).pack(fill="x", pady=2)
        ttk.Button(w_btns, text="Remove", command=self.remove_offset).pack(fill="x", pady=2)

        ttk.Label(
            warn_frame,
            text="e.g. 14, 7, 3, 1 = warn 2 weeks and 1 week before, then 3 days and 1 day before. "
                 "The first warning (largest number) also sets \"upcoming\" (orange).",
            foreground="#555555", justify="left", wraplength=300,
        ).pack(side="left", padx=8, pady=8, anchor="w")

        # --- Minimum time between first warning and deletion ---
        notice_row = ttk.Frame(content)
        notice_row.pack(fill="x", padx=16, pady=(0, 6))
        self.min_notice_enabled_var = tk.BooleanVar(value=self.cfg.get("min_notice_enabled", True))
        self.min_notice_var = tk.StringVar(value=str(self.cfg.get("min_notice_days", 14)))
        notice_spin = ttk.Spinbox(notice_row, from_=1, to=365, textvariable=self.min_notice_var, width=6)

        def _sync_notice_spin():
            notice_spin.state(["!disabled"] if self.min_notice_enabled_var.get() else ["disabled"])

        ttk.Checkbutton(notice_row, text="Minimum time between first warning and deletion (days):",
                        variable=self.min_notice_enabled_var, command=_sync_notice_spin).pack(side="left")
        notice_spin.pack(side="left", padx=(8, 0))
        _sync_notice_spin()
        self._help_button(notice_row, "min_notice").pack(side="left", padx=(6, 0))

        # --- Notification history --- (reset, mainly for testing)
        hist_frame = ttk.LabelFrame(content, text="Notification history")
        hist_frame.pack(fill="x", **pad)
        hist_btns = ttk.Frame(hist_frame)
        hist_btns.pack(anchor="w", padx=8, pady=(8, 2))
        ttk.Button(hist_btns, text="Reset Notification History...", command=self.on_reset_history).pack(side="left")
        self._ic_btn = ttk.Button(hist_btns, text="Initial Cleanup...", command=self.on_initial_cleanup)
        self._ic_btn.pack(side="left", padx=(8, 0))
        # after the preview: a red DELETE button (+ Cancel) replaces it, so the
        # Results and Visualization tabs can be checked before confirming
        self._ic_delete = tk.Label(hist_btns, text="DELETE\u2026", bg="#c0392b", fg="white",
                                   font=("TkDefaultFont", 11, "bold"), padx=12, pady=3, cursor="hand2")
        self._ic_delete.bind("<Button-1>", lambda _e: self.on_initial_cleanup_delete())
        self._ic_delete.bind("<Enter>", lambda _e: self._ic_delete.configure(bg="#a93226"))
        self._ic_delete.bind("<Leave>", lambda _e: self._ic_delete.configure(bg="#c0392b"))
        self._ic_cancel = ttk.Button(hist_btns, text="Cancel", command=self.on_initial_cleanup_cancel)
        self._ic_help = self._help_button(hist_btns, "initial_cleanup")
        self._ic_help.pack(side="left", padx=(6, 0))
        self._ic_pending = None
        ttk.Label(
            hist_frame,
            text="Which notifications were already sent is remembered per file \u2014 Processing PC: per "
                 "PROJECT folder \u2014 (real runs and scheduled dry runs). "
                 "Reset it \u2014 for everything or one user \u2014 to test notifications again.",
            foreground="#555555", justify="left", wraplength=540,
        ).pack(anchor="w", padx=8, pady=(0, 8))

        # --- Automatic scheduling ---
        sched_frame = self._make_section(content, "Automatic scheduling")
        sched_frame.pack(fill="x", **pad)

        self.schedule_mode_var = tk.StringVar(value=self.cfg.get("schedule_mode", "daily"))
        time_row = ttk.Frame(sched_frame)
        time_row.pack(fill="x", padx=8, pady=(8, 2))
        ttk.Radiobutton(time_row, text="Daily at", value="daily", variable=self.schedule_mode_var).pack(
            side="left"
        )
        hh, mm = (self.cfg.get("scan_time", "07:00").split(":") + ["07", "00"])[:2]
        self.hour_var = tk.StringVar(value=hh)
        self.minute_var = tk.StringVar(value=mm)
        ttk.Spinbox(time_row, from_=0, to=23, textvariable=self.hour_var, width=4, format="%02.0f").pack(
            side="left", padx=(8, 0)
        )
        ttk.Label(time_row, text=":").pack(side="left")
        ttk.Spinbox(time_row, from_=0, to=59, textvariable=self.minute_var, width=4, format="%02.0f").pack(
            side="left"
        )

        interval_row = ttk.Frame(sched_frame)
        interval_row.pack(fill="x", padx=8, pady=(0, 4))
        ttk.Radiobutton(interval_row, text="Every", value="interval", variable=self.schedule_mode_var).pack(
            side="left"
        )
        self.schedule_interval_var = tk.StringVar(value=str(self.cfg.get("schedule_interval", 30)))
        ttk.Spinbox(interval_row, from_=1, to=1440, textvariable=self.schedule_interval_var, width=5).pack(
            side="left", padx=(8, 4)
        )
        self.schedule_unit_var = tk.StringVar(value=self.cfg.get("schedule_interval_unit", "minutes"))
        ttk.Combobox(interval_row, textvariable=self.schedule_unit_var, values=["minutes", "hours"],
                     state="readonly", width=8).pack(side="left")
        ttk.Label(
            sched_frame,
            text=f"\u201cEvery\u201d is meant for testing (min. {MIN_SCHEDULE_INTERVAL_MINUTES} min); "
                 "every run sends the admin summary email.",
            foreground="#555555", wraplength=460, justify="left",
        ).pack(anchor="w", padx=30, pady=(0, 6))

        self.scheduled_dry_run_var = tk.BooleanVar(value=self.cfg.get("scheduled_dry_run", False))
        ttk.Checkbutton(
            sched_frame,
            text="Scheduled runs are dry runs\n(send warning/summary emails, never delete files)",
            variable=self.scheduled_dry_run_var,
        ).pack(anchor="w", padx=8, pady=(0, 8))

        self.paused_var = tk.BooleanVar(value=self.cfg.get("paused", False))
        ttk.Checkbutton(
            sched_frame,
            text="Paused — scheduled/background runs do nothing until unpaused\n"
                 "(manual Run Now still works; always saved)",
            variable=self.paused_var,
        ).pack(anchor="w", padx=8, pady=(0, 8))

        notebook = ttk.Notebook(sched_frame)
        notebook.pack(fill="x", padx=8, pady=8)

        win_tab = ttk.Frame(notebook)
        linux_tab = ttk.Frame(notebook)
        macos_tab = ttk.Frame(notebook)
        notebook.add(win_tab, text="Windows")
        notebook.add(linux_tab, text="Linux")
        notebook.add(macos_tab, text="macOS")

        self.startup_var = tk.BooleanVar(
            value=is_startup_enabled() if winreg is not None else self.cfg.get("run_at_startup", False)
        )
        win_check = ttk.Checkbutton(
            win_tab,
            text="Run automatically in the background\n(starts on \"Save Settings\" and at every Windows login;\n"
                 "keeps running after this window is closed)",
            variable=self.startup_var,
        )
        win_check.pack(anchor="w", padx=8, pady=8)
        self.win_status = self._make_status_row(win_tab)
        if winreg is None:
            win_check.state(["disabled"])
            ttk.Label(
                win_tab, text="Not running on Windows — this tab has no effect here.",
                foreground="#555555",
            ).pack(anchor="w", padx=8)

        ttk.Label(
            linux_tab,
            text="Uses a systemd --user timer (survives sleep, catches up if missed).",
            foreground="#555555", justify="left",
        ).pack(anchor="w", padx=8, pady=(8, 4))
        self.linux_status = self._make_status_row(linux_tab)
        linux_btn_row = ttk.Frame(linux_tab)
        linux_btn_row.pack(anchor="w", padx=8, pady=8)
        self.linux_toggle_btn = ttk.Button(
            linux_btn_row, text="Enable / disable", command=self.on_toggle_linux_timer
        )
        self.linux_toggle_btn.pack(side="left")
        if not sys.platform.startswith("linux"):
            self.linux_toggle_btn.state(["disabled"])
            ttk.Label(
                linux_tab, text="Not running on Linux — this tab has no effect here.",
                foreground="#555555",
            ).pack(anchor="w", padx=8)
        self._refresh_linux_status()

        macos_intro = ttk.Frame(macos_tab)
        macos_intro.pack(fill="x", padx=8, pady=(8, 4))
        ttk.Label(
            macos_intro,
            text="Uses a launchd background job with the SAVED settings. Folders in Desktop, "
                 "Documents, cloud storage or on external drives need Full Disk Access.",
            foreground="#555555", justify="left", wraplength=480,
        ).pack(side="left", anchor="w")
        self._help_button(macos_intro, "macos_scheduling").pack(side="right", anchor="n")
        self.macos_status = self._make_status_row(macos_tab)
        macos_btn_row = ttk.Frame(macos_tab)
        macos_btn_row.pack(anchor="w", padx=8, pady=8)
        self.macos_toggle_btn = ttk.Button(
            macos_btn_row, text="Enable / disable", command=self.on_toggle_macos_launchd
        )
        self.macos_toggle_btn.pack(side="left")
        self.macos_trigger_btn = ttk.Button(
            macos_btn_row, text="Run background job now (test)", command=self.on_trigger_macos_launchd
        )
        self.macos_trigger_btn.pack(side="left", padx=(8, 0))
        if sys.platform != "darwin":
            self.macos_toggle_btn.state(["disabled"])
            self.macos_trigger_btn.state(["disabled"])
            ttk.Label(
                macos_tab, text="Not running on macOS — this tab has no effect here.",
                foreground="#555555",
            ).pack(anchor="w", padx=8)
        self._refresh_macos_status()
        self._refresh_windows_status()

        # --- Email settings ---
        content = self._make_scrollable_area(email_tab)
        self._add_remember_row(content, "email")
        mail_frame = self._make_section(content, "Email settings")
        mail_frame.pack(fill="x", **pad)

        self.smtp_server_var = tk.StringVar(value=self.cfg["smtp_server"])
        self.smtp_port_var = tk.StringVar(value=str(self.cfg["smtp_port"]))
        self.use_ssl_var = tk.BooleanVar(value=self.cfg["use_ssl"])
        self.smtp_user_var = tk.StringVar(value=self.cfg["smtp_user"])
        self.smtp_password_var = tk.StringVar(value=self.cfg["smtp_password"])
        self.mail_from_var = tk.StringVar(value=self.cfg["mail_from"])
        self.mail_to_var = tk.StringVar(value=self.cfg["mail_to"])

        # 4-column grid: label | entry | label | entry (only the entries stretch)
        self._labeled_entry(mail_frame, "SMTP server:", self.smtp_server_var, 0, 0, width=16)
        self._labeled_entry(mail_frame, "Port:", self.smtp_port_var, 0, 2, width=6)
        self._labeled_entry(mail_frame, "Username:", self.smtp_user_var, 1, 0, width=16)
        self._labeled_entry(mail_frame, "Password:", self.smtp_password_var, 1, 2, width=12, show="*")

        ssl_row = ttk.Frame(mail_frame)
        ssl_row.grid(row=2, column=0, columnspan=4, sticky="we", padx=8, pady=2)
        ttk.Checkbutton(ssl_row, text="Use STARTTLS", variable=self.use_ssl_var).pack(side="left")
        self.password_storage_var = tk.StringVar()
        ttk.Label(ssl_row, textvariable=self.password_storage_var, foreground="#555555").pack(side="right")
        self._refresh_password_storage_label()

        self._labeled_entry(mail_frame, "From address:", self.mail_from_var, 3, 0, width=16, colspan=3)
        self._labeled_entry(mail_frame, "Admin address(es):", self.mail_to_var, 4, 0, width=16, colspan=3)
        ttk.Label(mail_frame, text="Several admin addresses: separate them with commas.",
                  foreground="#555555").grid(row=5, column=1, columnspan=3, sticky="w", padx=8, pady=(0, 4))

        summary_row = ttk.Frame(mail_frame)
        summary_row.grid(row=6, column=0, columnspan=4, sticky="we", padx=8, pady=4)
        self.send_summary_var = tk.BooleanVar(value=self.cfg.get("send_admin_summary", True))
        sr1 = ttk.Frame(summary_row)
        sr1.pack(fill="x")
        ttk.Button(sr1, text="Send Test Email", command=self.on_test_email).pack(side="right")
        ttk.Checkbutton(
            sr1, text="Email the admin a run summary", variable=self.send_summary_var,
        ).pack(side="left")
        # how often (every run / only when something happened / weekly)
        sr2 = ttk.Frame(summary_row)
        sr2.pack(fill="x", pady=(4, 0))
        ttk.Label(sr2, text="Send it:").pack(side="left", padx=(22, 4))
        mode = self.cfg.get("admin_summary_mode", "news")
        self.summary_mode_var = tk.StringVar(
            value=ADMIN_SUMMARY_MODE_LABELS.get(mode, ADMIN_SUMMARY_MODE_LABELS["news"]))
        mode_box = ttk.Combobox(sr2, textvariable=self.summary_mode_var, state="readonly", width=31,
                                values=[ADMIN_SUMMARY_MODE_LABELS[m_] for m_ in ADMIN_SUMMARY_MODES])
        mode_box.pack(side="left")
        try:
            wd = int(self.cfg.get("admin_summary_weekday", 0)) % 7
        except (TypeError, ValueError):
            wd = 0
        self.summary_weekday_var = tk.StringVar(value=WEEKDAY_NAMES[wd])
        self._summary_on_label = ttk.Label(sr2, text="on")
        self._summary_weekday_box = ttk.Combobox(sr2, textvariable=self.summary_weekday_var, state="readonly",
                                                 width=10, values=list(WEEKDAY_NAMES))
        self._help_button(sr2, "admin_summary_mode").pack(side="right")

        def _sync_weekday(*_a):
            weekly = self.summary_mode_var.get() == ADMIN_SUMMARY_MODE_LABELS["weekly"]
            if weekly:
                self._summary_on_label.pack(side="left", padx=(6, 4))
                self._summary_weekday_box.pack(side="left")
            else:
                self._summary_on_label.pack_forget()
                self._summary_weekday_box.pack_forget()

        mode_box.bind("<<ComboboxSelected>>", _sync_weekday)
        _sync_weekday()

        preview_row = ttk.Frame(mail_frame)
        preview_row.grid(row=7, column=0, columnspan=4, sticky="w", padx=8, pady=4)
        ttk.Label(preview_row, text="Preview (Dry Run) sends:").pack(side="left")
        if self.cfg.get("dry_run_sends_email", False):
            _pv = PREVIEW_EMAIL_LABELS["all"]
        elif self.cfg.get("dry_run_admin_email", False):
            _pv = PREVIEW_EMAIL_LABELS["admin"]
        else:
            _pv = PREVIEW_EMAIL_LABELS["none"]
        self.preview_email_var = tk.StringVar(value=_pv)
        ttk.Combobox(preview_row, textvariable=self.preview_email_var, state="readonly", width=30,
                     values=list(PREVIEW_EMAIL_LABELS.values())).pack(side="left", padx=(6, 4))
        self._help_button(preview_row, "preview_emails").pack(side="left")
        ttk.Label(preview_row, text="(files are never deleted)", foreground="#555555").pack(side="left", padx=(6, 0))

        self.queue_emails_var = tk.BooleanVar(value=self.cfg.get("queue_emails_instead_of_sending", False))
        ttk.Checkbutton(
            mail_frame,
            text="Queue emails instead of sending (if SMTP doesn't work here \u2014\n"
                 "export the queue and send it from a computer where it does)",
            variable=self.queue_emails_var,
        ).grid(row=8, column=0, columnspan=4, sticky="w", padx=8, pady=4)

        queue_row = ttk.Frame(mail_frame)
        queue_row.grid(row=9, column=0, columnspan=4, sticky="w", padx=30, pady=(0, 6))
        self.queue_status_var = tk.StringVar()
        ttk.Label(queue_row, textvariable=self.queue_status_var, foreground="#555555").pack(side="left")
        ttk.Button(queue_row, text="Export Queue...", command=self.on_export_mail_queue).pack(
            side="left", padx=(12, 4)
        )
        ttk.Button(queue_row, text="Import Queue...", command=self.on_import_mail_queue).pack(
            side="left", padx=4
        )
        ttk.Button(queue_row, text="Send Queue Now", command=self.on_send_mail_queue).pack(
            side="left", padx=4
        )
        self._refresh_queue_status()

        self.send_general_var = tk.BooleanVar(value=self.cfg.get("send_general_folder_emails", False))
        ttk.Checkbutton(
            mail_frame,
            text="Also send the admin separate warning/deletion emails for the\n"
                 "General folders (normally covered by the run summary)",
            variable=self.send_general_var,
        ).grid(row=10, column=0, columnspan=4, sticky="w", padx=8, pady=(4, 8))

        for col, weight in enumerate((0, 1, 0, 1)):
            mail_frame.grid_columnconfigure(col, weight=weight)

        # --- Help ---
        content = self._make_scrollable_area(help_tab)
        help_box = ttk.Frame(content)
        help_box.pack(anchor="center", pady=(28, 28))
        ttk.Label(help_box, text="PoL CleanUp guide", font=("TkDefaultFont", 16, "bold")).pack()
        ttk.Label(
            help_box,
            text="What the tool does, how to set it up and test it safely, and what each tab is for.",
            foreground="#555555",
        ).pack(pady=(4, 16))
        style = ttk.Style()
        style.configure("Guide.TButton", font=("TkDefaultFont", 13, "bold"), padding=(24, 10))
        ttk.Button(help_box, text="Read guide", style="Guide.TButton", command=self.on_open_guide).pack()
        self.guide_status_var = tk.StringVar(value="")
        ttk.Label(help_box, textvariable=self.guide_status_var, foreground="#888888").pack(pady=(8, 0))

        # --- About ---
        content = self._make_scrollable_area(about_tab)
        about = ttk.Frame(content)
        about.pack(fill="x", padx=16, pady=12)
        ttk.Label(about, text="PoL CleanUp", font=("TkDefaultFont", 16, "bold")).pack(anchor="w")
        ttk.Label(
            about, text="Age-based folder cleanup with email notifications for the PoL Microscopy facility.",
            foreground="#555555",
        ).pack(anchor="w", pady=(2, 10))
        ttk.Label(about, text=ABOUT_CREDIT, wraplength=560, justify="left").pack(anchor="w", pady=(0, 6))
        self._draw_broom(about)

        contact = ttk.Frame(about)
        contact.pack(anchor="w", fill="x")
        for line in ("PoL Microscopy", "Physics of Life (PoL), TU Dresden", "Arnoldstraße 18, 01307 Dresden"):
            ttk.Label(contact, text=line, font=("TkDefaultFont", 10, "bold") if line == "PoL Microscopy"
                      else None).pack(anchor="w")

        def _link(parent, text, target):
            lbl = ttk.Label(parent, text=text, foreground="#1a5fb4", cursor="hand2")
            lbl.bind("<Button-1>", lambda e: webbrowser.open(target))
            lbl.pack(anchor="w")

        _link(contact, "pol_microscopy@tu-dresden.de", "mailto:pol_microscopy@tu-dresden.de")
        _link(contact, "https://physics-of-life.tu-dresden.de/polmicro",
              "https://physics-of-life.tu-dresden.de/polmicro")


        # --- Action buttons --- (outside the tabs — pinned below the Notebook,
        # visible no matter which tab is selected)
        action_frame = ttk.Frame(settings_pane)
        action_frame.pack(fill="x", **pad)
        ttk.Button(action_frame, text="Save Settings", command=self.on_save).pack(side="left", padx=4)
        self.preview_btn = ttk.Button(action_frame, text="Preview (Dry Run)",
                                      command=lambda: self.on_run(dry_run=True))
        self.preview_btn.pack(side="left", padx=4)
        self.run_btn = ttk.Button(action_frame, text="Run Now", command=lambda: self.on_run(dry_run=False))
        self.run_btn.pack(side="left", padx=4)
        ttk.Button(action_frame, text="Clear Log", command=self.on_clear_log).pack(side="left", padx=4)
        self.pause_button = ttk.Button(action_frame, text="", command=self.on_toggle_pause)
        self.pause_button.pack(side="right", padx=4)

        def _log_pos_button_text():
            return "\u2b07 Put Log below" if self._log_pos == "right" else "\u27a1 Put Log right"

        self._refresh_pause_button()

        # --- Progress --- (also pinned below the Notebook, always visible)
        progress_frame = ttk.Frame(settings_pane)
        progress_frame.pack(fill="x", **pad)
        self.progress_bar = ttk.Progressbar(progress_frame, mode="determinate", maximum=1, value=0)
        self.progress_bar.pack(fill="x", side="top")
        self.progress_label_var = tk.StringVar(value="")
        ttk.Label(progress_frame, textvariable=self.progress_label_var, foreground="#555555").pack(
            anchor="w", pady=(2, 0)
        )

        # --- Log / Visualization --- (own pane below the settings, not inside
        # the scrollable area, so it keeps its size — and stays visible — no
        # matter how long the settings section above gets)
        log_frame = ttk.Notebook(log_pane)
        log_frame.pack(fill="both", expand=True, padx=8, pady=4)

        log_tab = ttk.Frame(log_frame)
        results_tab = ttk.Frame(log_frame)
        viz_tab = ttk.Frame(log_frame)
        log_frame.add(log_tab, text="Log")
        log_frame.add(results_tab, text="Results")
        log_frame.add(viz_tab, text="Visualization")

        log_controls = ttk.Frame(log_tab)
        log_controls.pack(fill="x", padx=8, pady=(8, 0))
        ttk.Button(log_controls, text="Export as Text", command=self.on_export_log).pack(side="left")

        self.log_widget = scrolledtext.ScrolledText(log_tab, height=28, state="disabled", wrap="word")
        self.log_widget.pack(fill="both", expand=True, padx=8, pady=8)
        self._init_log_styles(self.log_widget)
        self._init_help_tags()
        self._log_notebook, self._log_tab = log_frame, log_tab

        # Results: the per-entity folder-breakdown trees and the final
        # CLEANUP RUN SUMMARY — kept out of the Log
        # tab, which is scan progress only. Rebuilt fresh from the last
        # run's cached data whenever "Subfolders per level" changes here
        # (no rescan), same pattern as the Visualization tab's Depth.
        results_controls = ttk.Frame(results_tab)
        results_controls.pack(fill="x", padx=8, pady=(8, 0))
        ttk.Label(results_controls, text="Subfolders per level:").pack(side="left")
        self.results_children_var = tk.StringVar(value=str(self.cfg.get("folder_tree_max_children", 5)))
        results_children_spin = ttk.Spinbox(
            results_controls, from_=1, to=50, textvariable=self.results_children_var, width=4,
            command=self._on_results_children_change,
        )
        results_children_spin.pack(side="left", padx=(4, 0))
        results_children_spin.bind("<Return>", lambda e: self._on_results_children_change())
        results_children_spin.bind("<FocusOut>", lambda e: self._on_results_children_change())
        ttk.Button(results_controls, text="Export as Text", command=self.on_export_results).pack(
            side="left", padx=(16, 0)
        )

        # no wrapping: keeps the tree and the "By folder" table aligned
        results_hscroll = ttk.Scrollbar(results_tab, orient="horizontal")
        self.results_widget = scrolledtext.ScrolledText(results_tab, height=28, state="disabled", wrap="none",
                                                        xscrollcommand=results_hscroll.set)
        results_hscroll.configure(command=self.results_widget.xview)
        results_hscroll.pack(side="bottom", fill="x", padx=8)
        self.results_widget.pack(fill="both", expand=True, padx=8, pady=(8, 0))
        self._init_log_styles(self.results_widget)
        self._last_run_data = None
        self._show_results_placeholder()

        # Dark, terminal-style colored tree of the last run's folder sizes —
        # green/orange/red for current/upcoming/overdue bytes — rendered
        # with plain tkinter.Text color tags and Unicode block characters for
        # the bars, so this needs no extra packages beyond the stdlib. Filled
        # in by _render_visualization() after each run; empty until then.
        # Both controls below only change how this LIVE view is rendered
        # (re-drawn instantly from the last run's already-scanned data, no
        # rescan). Export writes exactly what's currently shown — this
        # depth, this subfolder count, this data — to the Logs folder; it
        # only happens when that button is clicked, never automatically.
        viz_controls = ttk.Frame(viz_tab)
        viz_controls.pack(fill="x", padx=8, pady=(8, 0))
        ttk.Label(viz_controls, text="Depth:").pack(side="left")
        self.viz_depth_var = tk.StringVar(value=str(self.cfg.get("folder_tree_max_depth", 3)))
        viz_depth_spin = ttk.Spinbox(
            viz_controls, from_=1, to=20, textvariable=self.viz_depth_var, width=4,
            command=self._on_viz_control_change,
        )
        viz_depth_spin.pack(side="left", padx=(4, 0))
        viz_depth_spin.bind("<Return>", lambda e: self._on_viz_control_change())
        viz_depth_spin.bind("<FocusOut>", lambda e: self._on_viz_control_change())
        ttk.Label(viz_controls, text="Subfolders:").pack(side="left", padx=(12, 0))
        self.viz_children_var = tk.StringVar(value=str(self.cfg.get("folder_tree_max_children", 5)))
        viz_children_spin = ttk.Spinbox(
            viz_controls, from_=1, to=50, textvariable=self.viz_children_var, width=4,
            command=self._on_viz_control_change,
        )
        viz_children_spin.pack(side="left", padx=(4, 0))
        viz_children_spin.bind("<Return>", lambda e: self._on_viz_control_change())
        viz_children_spin.bind("<FocusOut>", lambda e: self._on_viz_control_change())

        # User selector: "All folders" (the full view) or one PROJECTS owner
        # (email-named subfolder) at a time. The list is refilled after every
        # scan; ◀ / ▶ step through owners in alphabetical order, wrapping
        # around, so you can page through users quickly.
        viz_user_row = ttk.Frame(viz_tab)
        viz_user_row.pack(fill="x", padx=8, pady=(6, 0))
        ttk.Button(viz_user_row, text="Export as HTML", command=self.on_export_visualization).pack(
            side="right", padx=(12, 0)
        )
        ttk.Button(viz_user_row, text="\u25b6", width=3, command=lambda: self._viz_step_user(1)).pack(
            side="right", padx=(2, 0)
        )
        ttk.Button(viz_user_row, text="\u25c0", width=3, command=lambda: self._viz_step_user(-1)).pack(
            side="right", padx=(8, 0)
        )
        ttk.Label(viz_user_row, text="User:").pack(side="left")
        self.viz_user_var = tk.StringVar(value=self.VIZ_ALL_LABEL)
        self.viz_user_combo = ttk.Combobox(
            viz_user_row, textvariable=self.viz_user_var, values=[self.VIZ_ALL_LABEL],
            state="readonly", width=20,
        )
        self.viz_user_combo.pack(side="left", padx=(4, 0), fill="x", expand=True)
        self.viz_user_combo.bind("<<ComboboxSelected>>", lambda e: self._render_visualization())
        # position / sizes of the selected user: own line, so it never gets cut off
        self.viz_user_info = ttk.Label(viz_tab, text="", foreground="#555555")
        self.viz_user_info.pack(fill="x", padx=8, pady=(2, 0))

        # "Log below" / "Log right": right end of each log tab's first row
        # (Log / Results / Visualization), so it's visible whichever is open.
        # Packed before the row's other widgets, so it keeps its space even
        # when the pane is narrow.
        self._log_pos_buttons = []
        for row in (log_controls, results_controls, viz_controls):
            btn = ttk.Button(row, text=_log_pos_button_text(), command=lambda: self._toggle_log_position())
            kids = row.pack_slaves()
            if kids:
                btn.pack(side="right", before=kids[0])
            else:
                btn.pack(side="right")
            self._log_pos_buttons.append(btn)

        viz_container = ttk.Frame(viz_tab)
        viz_container.pack(fill="both", expand=True, padx=8, pady=8)
        viz_vscroll = ttk.Scrollbar(viz_container, orient="vertical")
        viz_hscroll = ttk.Scrollbar(viz_container, orient="horizontal")
        self.viz_widget = tk.Text(
            viz_container, height=28, state="disabled", wrap="none",
            bg="#0d1117", fg="#d8dee9", insertbackground="#d8dee9",
            font=("Consolas", 10) if sys.platform == "win32" else ("Menlo", 11),
            yscrollcommand=viz_vscroll.set, xscrollcommand=viz_hscroll.set,
            borderwidth=0, highlightthickness=0,
        )
        viz_vscroll.configure(command=self.viz_widget.yview)
        viz_hscroll.configure(command=self.viz_widget.xview)
        viz_hscroll.pack(side="bottom", fill="x")
        self.viz_widget.pack(side="left", fill="both", expand=True)
        viz_vscroll.pack(side="right", fill="y")
        self._last_status_trees = None
        self._last_owner_trees = {}
        self._last_run_was_dry_run = True
        self._init_viz_tags()
        self._show_viz_placeholder()

        # The settings/log sash follows whichever tab is currently selected:
        # it sits right after that tab's own content, so a short tab (e.g.
        # Performance) hands the rest of the window to the log, while a tall
        # tab (e.g. Scheduling) keeps more of it for itself. The window's
        # overall height is fixed once at startup (based on the tallest tab,
        # capped at MAX_WINDOW_HEIGHT) — only this split moves when you
        # switch tabs; the user can still drag it manually at any time.
        def _settings_overhead(content_frame):
            """Everything in the settings pane that ISN'T the tab's own content:
            tab strip, notebook/canvas borders, action buttons, progress bar.
            Measured, not guessed: current pane height minus the height the
            tab's canvas actually got — that difference is the same whatever
            the pane size, since only the canvas stretches. Falls back to an
            estimate before the window is drawn."""
            try:
                pane_h = self._main_pane.sashpos(0)
                canvas_h = content_frame.master.winfo_height()
            except tk.TclError:
                pane_h = canvas_h = 0
            if pane_h > 1 and canvas_h > 1:
                return pane_h - canvas_h
            return (TAB_BAR_HEIGHT_ESTIMATE + action_frame.winfo_reqheight()
                    + progress_frame.winfo_reqheight())

        def _settings_height_for(content_frame, window_height):
            natural = _settings_overhead(content_frame) + content_frame.winfo_reqheight()
            target = min(natural, window_height - MIN_LOG_PANE_HEIGHT)
            return max(target, MIN_SETTINGS_PANE_HEIGHT)

        # Tab switching (bottom layout): the right split for a tab is measured
        # once and then remembered, so later switches move the divider in a
        # single step instead of re-measuring over several redraws; and a
        # new switch cancels any fitting still pending from the previous one.
        self._sash_cache = {}
        self._sash_gen = 0

        def _apply_sash(content_frame, attempts_left=5, gen=None):
            if content_frame is None or self._log_pos == "right":
                return
            if gen is None:
                self._sash_gen += 1
                gen = self._sash_gen
                cached = self._sash_cache.get((content_frame, self.winfo_height()))
                if cached is not None:
                    try:
                        if abs(self._main_pane.sashpos(0) - cached) > 1:
                            self._main_pane.sashpos(0, cached)
                    except tk.TclError:
                        pass
                    return
            elif gen != self._sash_gen:
                return  # superseded by a newer tab switch
            # Setting the sash position has to wait until the window manager
            # has actually granted any pending geometry() request and the
            # paned window has grown into it on screen — neither
            # update_idletasks() nor update() guarantee that's happened yet
            # (it depends on a round trip through the window manager), so a
            # short real timer delay is used instead of trying to do it in
            # the same call. A couple of retries covers a slow WM without
            # blocking indefinitely if something prevents it from ever
            # resizing (sashpos then just silently stays wherever Tk put it).
            self.update_idletasks()
            window_height = self.winfo_height()
            target = _settings_height_for(content_frame, window_height)
            if self._main_pane.winfo_height() >= target + MIN_LOG_PANE_HEIGHT or attempts_left <= 0:
                try:
                    self._main_pane.sashpos(0, int(target))
                except tk.TclError:
                    pass
                # the first pass may have used the pre-draw estimate; once the
                # canvas has its real size, re-measure and fix any remainder
                self.after(60, lambda: _fine_tune_sash(content_frame, gen=gen))
            else:
                self.after(30, lambda: _apply_sash(content_frame, attempts_left - 1, gen))

        def _fine_tune_sash(content_frame, rounds_left=4, gen=None):
            # A freshly shown tab's canvas can report a stale height for a
            # moment, so re-measure a few times until the split is stable —
            # then remember the result for this tab (and window height).
            if self._log_pos == "right" or (gen is not None and gen != self._sash_gen):
                return
            self.update_idletasks()
            target = _settings_height_for(content_frame, self.winfo_height())
            try:
                if abs(self._main_pane.sashpos(0) - target) > 1:
                    self._main_pane.sashpos(0, int(target))
                    if rounds_left > 0:
                        self.after(80, lambda: _fine_tune_sash(content_frame, rounds_left - 1, gen))
                        return
                self._sash_cache[(content_frame, self.winfo_height())] = int(target)
            except tk.TclError:
                pass

        def _apply_side_sash(attempts_left=8):
            # settings keep their normal width; the log gets the rest
            self.update_idletasks()
            pw = self._main_pane
            settings_w = getattr(self, "_settings_w_right", 640)
            if pw.winfo_width() >= settings_w + 200 or attempts_left <= 0:
                try:
                    pw.sashpos(0, min(settings_w, max(pw.winfo_width() - 300, 400)))
                except tk.TclError:
                    pass
            else:
                self.after(40, lambda: _apply_side_sash(attempts_left - 1))

        def _toggle_log_position():
            self._log_pos = "bottom" if self._log_pos == "right" else "right"
            self._sash_cache.clear()
            _build_pane()
            for btn in self._log_pos_buttons:
                btn.configure(text=_log_pos_button_text())
            try:  # remembered right away, like Pause
                disk_cfg = load_config()
                disk_cfg["log_position"] = self._log_pos
                save_config(disk_cfg)
                self.cfg["log_position"] = self._log_pos
            except Exception:
                pass
            _size_window_to_content()

        self._toggle_log_position = _toggle_log_position

        def _size_window_to_content():
            self.update_idletasks()
            tallest_tab = max((f.winfo_reqheight() for f in self._tab_content_frames), default=0)
            settings_natural = (
                TAB_BAR_HEIGHT_ESTIMATE + tallest_tab
                + action_frame.winfo_reqheight() + progress_frame.winfo_reqheight()
            )
            screen_w = max(self.winfo_screenwidth(), 900)
            screen_h = max(self.winfo_screenheight(), MIN_WINDOW_HEIGHT + 100)
            if self._log_pos == "right":
                # tabs on the left at their normal width, log on the right;
                # tall enough for the tallest tab
                # tabs: just as wide as their widest content / the action buttons need
                self._settings_w_right = max(
                    action_frame.winfo_reqwidth() + 16,
                    max((f.winfo_reqwidth() for f in self._tab_content_frames), default=0) + 24,
                )
                width = min(self._settings_w_right + LOG_PANE_WIDTH_RIGHT, screen_w - 40)
                window_height = max(MIN_WINDOW_HEIGHT, min(settings_natural + 10, MAX_WINDOW_HEIGHT,
                                                           screen_h - 80))
                self.minsize(900, MIN_WINDOW_HEIGHT)
                self.geometry(f"{width}x{window_height}")
                self.after(30, _apply_side_sash)
                return
            log_natural = log_frame.winfo_reqheight()
            total_natural = settings_natural + log_natural + 20  # pane borders/sash grip
            window_height = max(MIN_WINDOW_HEIGHT, min(total_natural, MAX_WINDOW_HEIGHT, screen_h - 80))
            self.minsize(600, MIN_WINDOW_HEIGHT)
            self.geometry(f"{SETTINGS_PANE_WIDTH}x{window_height}")

            try:
                selected = self.nametowidget(main_notebook.select())
                current_content = self._tab_frame_to_content.get(selected)
            except (KeyError, tk.TclError):
                current_content = None
            current_content = current_content or self._tab_frame_to_content.get(general_tab)
            self.after(30, lambda: _apply_sash(current_content))

        # Deferred to the window's first <Map> event rather than after_idle:
        # after_idle can fire before the toplevel has ever actually been
        # drawn on screen, at which point every widget still reports its
        # placeholder 1px size and the geometry/sash calculations above
        # would be computed from nonsense. <Map> only fires once the window
        # manager has actually realized the window, so real sizes are
        # available; unbind immediately so a later un-minimize doesn't
        # re-run this and fight the user's own resizing.
        def _on_first_map(event=None):
            self.unbind("<Map>")
            _size_window_to_content()

        self.bind("<Map>", _on_first_map)

        def _on_tab_changed(event=None):
            try:
                selected = self.nametowidget(main_notebook.select())
            except (KeyError, tk.TclError):
                return
            content_frame = self._tab_frame_to_content.get(selected)
            if content_frame is None:
                return
            if self._log_pos == "right":
                # no size changes here → force the redraw (see _repaint)
                repaint = self._tab_repaint.get(content_frame)
                if repaint is not None:
                    self.after_idle(repaint)
            else:
                _apply_sash(content_frame)

        main_notebook.bind("<<NotebookTabChanged>>", _on_tab_changed)

        # Follow scheduled (background) runs while this window is open.
        self.log_widget.tag_configure("scheduled", foreground="#1a6fb4")
        self._sched_offsets = {}
        for path in SCHEDULED_LOG_PATHS:
            try:
                self._sched_offsets[path] = path.stat().st_size  # start at the end: no old history
            except OSError:
                self._sched_offsets[path] = 0
        self._sched_partial = {}
        self._sched_busy = False
        self._sched_last_line = 0.0
        self._sched_activity = False
        self._sched_refreshing = False
        self.after(SCHEDULED_POLL_MS, self._poll_scheduled)

    def _make_scrollable_area(self, parent):
        """
        Wraps `parent` (typically one Notebook tab) in its own scrollable
        canvas + scrollbar and returns the inner content frame to pack
        widgets into. Each tab gets one of these independently, so a long
        tab scrolls on its own without affecting the others. Mouse-wheel
        scrolling is bound only while the pointer is over this particular
        canvas, so scrolling in one tab (or over the Log pane below) never
        scrolls a different tab's hidden content.
        """
        outer = ttk.Frame(parent)
        outer.pack(fill="both", expand=True)

        canvas = tk.Canvas(outer, highlightthickness=0)
        vscroll = ttk.Scrollbar(outer, orient="vertical", command=canvas.yview)
        pending = {"id": None}

        def _apply_scrollbar_visibility():
            # Only show the scrollbar when the tab's content doesn't fit.
            # Evaluated once the layout has settled (after_idle), so a tab
            # switch that briefly shows the tab at the previous tab's size
            # doesn't make the scrollbar appear and vanish again.
            pending["id"] = None
            try:
                first, last = canvas.yview()
            except tk.TclError:
                return
            if first <= 0.0 and last >= 1.0:
                if vscroll.winfo_ismapped():
                    vscroll.pack_forget()
            elif not vscroll.winfo_ismapped():
                vscroll.pack(side="right", fill="y", before=canvas)

        def _set_scroll(first, last):
            vscroll.set(first, last)
            if pending["id"] is None:
                pending["id"] = canvas.after(50, _apply_scrollbar_visibility)

        canvas.configure(yscrollcommand=_set_scroll)
        canvas.pack(side="left", fill="both", expand=True)
        vscroll.pack(side="right", fill="y", before=canvas)

        content = ttk.Frame(canvas)
        content_window = canvas.create_window((0, 0), window=content, anchor="nw")

        def _update_scrollregion():
            # Never smaller than the visible area: otherwise a short tab can
            # still be scrolled, and its content slides away from the top.
            bbox = canvas.bbox("all") or (0, 0, 0, 0)
            height = max(bbox[3], canvas.winfo_height())
            canvas.configure(scrollregion=(0, 0, bbox[2], height))
            if bbox[3] <= canvas.winfo_height():
                canvas.yview_moveto(0)

        def _on_content_configure(event):
            _update_scrollregion()

        def _on_canvas_configure(event):
            canvas.itemconfig(content_window, width=event.width)
            _update_scrollregion()

        content.bind("<Configure>", _on_content_configure)
        canvas.bind("<Configure>", _on_canvas_configure)

        def _on_mousewheel(event):
            first, last = canvas.yview()
            if first <= 0.0 and last >= 1.0:
                return  # everything fits — nothing to scroll
            if event.num == 4:
                canvas.yview_scroll(-1, "units")
            elif event.num == 5:
                canvas.yview_scroll(1, "units")
            else:
                canvas.yview_scroll(-1 if event.delta > 0 else 1, "units")

        def _bind_mousewheel(event):
            canvas.bind_all("<MouseWheel>", _on_mousewheel)
            canvas.bind_all("<Button-4>", _on_mousewheel)
            canvas.bind_all("<Button-5>", _on_mousewheel)

        def _unbind_mousewheel(event):
            canvas.unbind_all("<MouseWheel>")
            canvas.unbind_all("<Button-4>")
            canvas.unbind_all("<Button-5>")

        canvas.bind("<Enter>", _bind_mousewheel)
        canvas.bind("<Leave>", _unbind_mousewheel)

        def _repaint():
            # Re-shows the tab's content by hiding and re-showing the canvas
            # window that holds it. With the log on the right, revisiting a
            # tab changes no sizes, so nothing tells Tk to redraw it — on
            # macOS the content could then appear only after some later
            # event (a mouse move, a timer). Unmapping and remapping makes
            # Tk redraw it right away.
            try:
                canvas.itemconfigure(content_window, state="hidden")
                canvas.update_idletasks()
                canvas.itemconfigure(content_window, state="normal")
                canvas.update_idletasks()
            except tk.TclError:
                pass

        self._tab_content_frames.append(content)
        self._tab_frame_to_content[parent] = content
        self._tab_repaint[content] = _repaint
        return content

    def _refresh_pc_mode_ui(self):
        """Labels/enabled state that depend on the selected PC mode."""
        m = self.pc_mode_var.get()
        if m == "processing":
            self.pc_mode_desc.configure(text=(
                "Processing PC: inside PROJECTS/<email>/, every PROJECT<number> folder (PROJECT0, PROJECT1, "
                "... PROJECT99, optionally with a name such as PROJECT4_Zebrafish) is kept as a whole. It is deleted when it is older than the retention period "
                "AND nothing inside it changed for the “kept after last change” period. Differently "
                "named folders or loose files are reported to the user and admin, never deleted."))
            self.age_label.configure(text="PROJECT folder kept after creation (days):")
            self.ext_spin.state(["!disabled"])
        else:
            self.pc_mode_desc.configure(text=(
                "Acquisition PC: every file is tracked on its own and deleted once it is older than the "
                "deletion age (Scheduling tab)."))
            self.age_label.configure(text="Delete files older than (days):")
            self.ext_spin.state(["disabled"])

    def _on_pc_mode_change(self):
        m = self.pc_mode_var.get()
        old = self._pc_mode_shown
        if m == old:
            return
        choice = self._ask_mode_switch(m)
        if choice == "cancel":
            self.pc_mode_var.set(old)  # stay in the previous mode
            return
        self._pc_mode_shown = m
        if choice == "defaults":
            d = MODE_DEFAULTS[m]
            self.age_var.set(str(d["max_age_days"]))
            if "project_extension_days" in d:
                self.ext_var.set(str(d["project_extension_days"]))
            self.warn_listbox.delete(0, "end")
            for o in d["warning_offsets_days"]:
                self.warn_listbox.insert("end", str(o))
        self._refresh_pc_mode_ui()
        self.log(f"Mode switched to {PC_MODE_LABELS[m]}"
                 + (" (default settings applied)" if choice == "defaults" else " (settings kept)")
                 + " \u2014 click Save Settings to keep it.")

    def _ask_mode_switch(self, mode):
        """Small modal dialog: 'defaults' | 'keep' | 'cancel'."""
        d = MODE_DEFAULTS[mode]
        rows = []
        if mode == "processing":
            rows.append(("Keep PROJECT folders after creation", f"{d['max_age_days']} days"))
            rows.append(("Keep after last change", f"{d['project_extension_days']} days"))
        else:
            rows.append(("Delete files older than", f"{d['max_age_days']} days"))
        rows.append(("Warnings before deletion", ", ".join(str(o) for o in d["warning_offsets_days"]) + " days"))

        result = {"v": "cancel"}
        dlg = tk.Toplevel(self)
        dlg.title(f"Switch to {PC_MODE_LABELS[mode]}")
        dlg.transient(self)
        dlg.resizable(False, False)
        body = ttk.Frame(dlg, padding=16)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=f"Switch to {PC_MODE_LABELS[mode]}?",
                  font=("TkDefaultFont", 12, "bold")).grid(row=0, column=0, columnspan=2, sticky="w")
        ttk.Label(body, text="Default settings for this mode:", foreground="#555555").grid(
            row=1, column=0, columnspan=2, sticky="w", pady=(8, 4))
        for i, (label, value) in enumerate(rows, start=2):
            ttk.Label(body, text=label).grid(row=i, column=0, sticky="w", padx=(8, 16))
            ttk.Label(body, text=value, font=("TkDefaultFont", 10, "bold")).grid(row=i, column=1, sticky="w")
        btns = ttk.Frame(body)
        btns.grid(row=len(rows) + 2, column=0, columnspan=2, sticky="e", pady=(16, 0))

        def done(v):
            result["v"] = v
            dlg.destroy()

        ttk.Button(btns, text="Cancel", command=lambda: done("cancel")).pack(side="right")
        ttk.Button(btns, text="Switch, keep my settings", command=lambda: done("keep")).pack(
            side="right", padx=(0, 6))
        ok = ttk.Button(btns, text="Switch and use defaults", command=lambda: done("defaults"))
        ok.pack(side="right", padx=(0, 6))
        dlg.protocol("WM_DELETE_WINDOW", lambda: done("cancel"))
        dlg.bind("<Escape>", lambda e: done("cancel"))
        dlg.bind("<Return>", lambda e: done("defaults"))
        dlg.update_idletasks()
        x = self.winfo_rootx() + (self.winfo_width() - dlg.winfo_reqwidth()) // 2
        y = self.winfo_rooty() + (self.winfo_height() - dlg.winfo_reqheight()) // 3
        dlg.geometry(f"+{max(x, 0)}+{max(y, 0)}")
        ok.focus_set()
        try:
            dlg.grab_set()
        except tk.TclError:
            pass
        self.wait_window(dlg)
        return result["v"]

    def _on_toggle_delete_outside(self):
        """Explicit confirmation before enabling deletion outside PROJECTS."""
        if not self.delete_outside_var.get():
            return
        folders = "\n".join(f"  • {f}" for f in self.folder_listbox.get(0, "end")) or "  (none yet)"
        if not messagebox.askyesno(
            "Enable deletion outside PROJECTS folders?",
            "WARNING: with this enabled, EVERY file older than the deletion age anywhere in the "
            "General folders will be deleted — not only files inside PROJECTS folders:\n\n"
            f"{folders}\n\n"
            "If a General folder is a whole drive (e.g. D:\\), that means old files anywhere on "
            "that drive. Files outside PROJECTS still get a final notice run before deletion, but "
            "their owners are NOT emailed — only the admin run summary reports them.\n\n"
            "Enable deletion outside PROJECTS folders?",
            icon="warning", default="no",
        ):
            self.delete_outside_var.set(False)

    RESET_ALL_LABEL = "Everything (all folders)"

    def on_reset_history(self):
        """
        Small dialog: pick a scope (everything, or one General / owner /
        unassigned entity) and forget its notification history — mainly for
        testing notifications again without waiting for real dates.
        """
        cfg = self._collect_config()
        try:
            names = [e["name"] for e in discover_entities(cfg) if not e.get("excluded")]
        except Exception:
            names = []
        n_entries = len(load_state())

        win = tk.Toplevel(self)
        win.title("Reset Notification History")
        win.transient(self)
        win.resizable(False, False)
        body = ttk.Frame(win, padding=14)
        body.pack(fill="both", expand=True)

        ttk.Label(
            body,
            text=(f"The tool remembers, per file (Processing PC: per PROJECT folder), which\n"
                  f"notifications were already sent ({n_entries} entries, stored in\n{STATE_PATH}).\n\n"
                  "Resetting makes the next run treat the chosen data as if nothing had ever\n"
                  "been sent: warnings go out again, and data already past its deletion date\n"
                  "is warned first and deleted no sooner than the \u201cminimum time between\n"
                  "first warning and deletion\u201d (if that is off: one run later) \u2014 never at once.\n"
                  "The reset itself deletes no files. A backup of the history is kept."),
            justify="left",
        ).pack(anchor="w")

        row = ttk.Frame(body)
        row.pack(fill="x", pady=(12, 0))
        ttk.Label(row, text="Reset for:").pack(side="left")
        scope_var = tk.StringVar(value=self.RESET_ALL_LABEL)
        ttk.Combobox(
            row, textvariable=scope_var, values=[self.RESET_ALL_LABEL] + names,
            state="readonly", width=44,
        ).pack(side="left", padx=(6, 0))

        btns = ttk.Frame(body)
        btns.pack(fill="x", pady=(14, 0))

        def do_reset():
            scope = scope_var.get()
            label = "ALL folders" if scope == self.RESET_ALL_LABEL else scope
            if not messagebox.askyesno(
                "Confirm reset",
                f"Forget the notification history for {label}?", parent=win,
            ):
                return
            removed, backup = reset_warning_history(
                cfg, None if scope == self.RESET_ALL_LABEL else [scope]
            )
            win.destroy()
            if removed:
                msg = f"Notification history reset for {label}: {removed} file record(s) removed."
                if backup:
                    msg += f"\nBackup of the previous history: {backup}"
            else:
                msg = f"Nothing to reset for {label} — no notification history recorded there."
            self.log(msg)

        ttk.Button(btns, text="Reset", command=do_reset).pack(side="right")
        ttk.Button(btns, text="Cancel", command=win.destroy).pack(side="right", padx=(0, 6))
        win.grab_set()

    def _draw_broom(self, parent):
        """The little text-art broom on the About tab, centered, in color."""
        try:
            bg = ttk.Style().lookup("TFrame", "background") or self.cget("background")
        except tk.TclError:
            bg = self.cget("background")
        from tkinter import font as tkfont
        art_font = tkfont.nametofont("TkFixedFont").copy()
        art_font.configure(size=13)
        face_font = art_font.copy()
        face_font.configure(weight="bold")
        self._broom_fonts = (art_font, face_font)  # keep references alive
        t = tk.Text(parent, width=_BROOM_WIDTH, height=len(_BROOM_ART), font=art_font,
                    borderwidth=0, highlightthickness=0, background=bg, cursor="arrow",
                    wrap="none", takefocus=0)
        for tag, color in _BROOM_COLORS.items():
            t.tag_configure(tag, foreground=color)
        t.tag_configure("face", foreground=_BROOM_COLORS["face"], font=face_font)
        for n, pieces in enumerate(_BROOM_ART):
            col = 0
            for start, text, tag in sorted(pieces):
                if start > col:
                    t.insert("end", " " * (start - col))
                t.insert("end", text, tag)
                col = start + len(text)
            if n < len(_BROOM_ART) - 1:
                t.insert("end", "\n")
        t.configure(state="disabled")
        t.pack(anchor="center", pady=(4, 12))

    def on_open_guide(self):
        """Opens PoL_CleanUp_Help.html from the tool's own folder (it ships
        with the tool) in the default browser."""
        guide = _tool_dir() / HELP_GUIDE_FILENAME
        if guide.exists():
            webbrowser.open(guide.as_uri())
            self.guide_status_var.set("Opened in your web browser.")
        else:
            self.guide_status_var.set(f"{HELP_GUIDE_FILENAME} was not found next to the tool.")
            self.log(f"Guide not found: {guide}")

    def _make_section(self, parent, title):
        """A LabelFrame with `title` in its header. (What gets saved is decided
        per tab, see _add_remember_row.)"""
        header = ttk.Frame(parent)
        ttk.Label(header, text=title).pack(side="left")
        return ttk.LabelFrame(parent, labelwidget=header)

    def _add_remember_row(self, content, tab_key):
        """The tab's single "Remember" checkbox, top right of the tab."""
        row = ttk.Frame(content)
        row.pack(fill="x", padx=8, pady=(4, 0))
        var = tk.BooleanVar(value=_remember_flags(self.cfg).get(tab_key, True))
        self.remember_vars[tab_key] = var
        ttk.Checkbutton(row, text="Remember tab settings", variable=var).pack(side="right")

    def _refresh_password_storage_label(self):
        if not self.smtp_password_var.get():
            self.password_storage_var.set("")
        elif keyring_backend_available():
            self.password_storage_var.set("\U0001f512 OS keychain")
        else:
            self.password_storage_var.set("\u26a0 local file (owner-only)")

    def _labeled_entry(self, parent, label, var, row, col, width=24, show=None, colspan=1):
        ttk.Label(parent, text=label).grid(row=row, column=col, sticky="w", padx=8, pady=4)
        entry = ttk.Entry(parent, textvariable=var, width=width, show=show)
        entry.grid(row=row, column=col + 1, columnspan=colspan, sticky="we", padx=8, pady=4)
        return entry

    # -- folder / projects-root list handlers --
    def add_folder(self):
        folder = filedialog.askdirectory()
        if folder:
            self.folder_listbox.insert("end", folder)

    def remove_folder(self):
        for i in reversed(self.folder_listbox.curselection()):
            self.folder_listbox.delete(i)

    # -- warning offset handlers --
    def add_offset(self):
        try:
            val = int(self.new_offset_var.get())
        except ValueError:
            messagebox.showwarning("Invalid value", "Enter a whole number of days.")
            return
        existing = [int(v) for v in self.warn_listbox.get(0, "end")]
        if val in existing:
            return
        existing.append(val)
        existing.sort(reverse=True)
        self.warn_listbox.delete(0, "end")
        for v in existing:
            self.warn_listbox.insert("end", str(v))

    def remove_offset(self):
        for i in reversed(self.warn_listbox.curselection()):
            self.warn_listbox.delete(i)

    # -- Linux timer handlers --
    # --- colored "Status:" rows on the Windows / Linux / macOS scheduling sub-tabs
    _STATUS_STYLES = {
        "enabled": ("\u25cf ENABLED", "#ffffff", "#2e8b57"),
        "paused": ("\u23f8 ENABLED \u2014 PAUSED", "#ffffff", "#d9822b"),
        "disabled": ("\u25cb DISABLED", "#ffffff", "#c0392b"),
        "na": ("n/a", "#555555", "#e5e7eb"),
    }

    def _make_status_row(self, parent):
        """'Status:' + a colored pill + a grey detail text. Returns (pill, detail)."""
        row = ttk.Frame(parent)
        row.pack(anchor="w", fill="x", padx=8, pady=(2, 0))
        ttk.Label(row, text="Status:").pack(side="left")
        pill = tk.Label(row, text="", font=("TkDefaultFont", 10, "bold"), padx=8, pady=1, bd=0)
        pill.pack(side="left", padx=(6, 8))
        detail = ttk.Label(row, text="", foreground="#555555", wraplength=420, justify="left")
        detail.pack(side="left")
        return pill, detail

    def _set_status(self, status_row, state, detail=""):
        pill, detail_lbl = status_row
        if state == "enabled" and self.cfg.get("paused", False):
            state = "paused"
            detail = (detail + "  \u2014  " if detail else "") + "runs do nothing until resumed"
        text, fg, bg = self._STATUS_STYLES[state]
        pill.configure(text=text, fg=fg, bg=bg)
        detail_lbl.configure(text=detail)

    def _refresh_all_statuses(self):
        self._refresh_windows_status()
        self._refresh_linux_status()
        self._refresh_macos_status()

    def _refresh_windows_status(self):
        if winreg is None:
            self._set_status(self.win_status, "na", "not Windows")
            return
        try:
            enabled = is_startup_enabled()
        except Exception:
            enabled = False
        if not enabled:
            self._set_status(self.win_status, "disabled")
            return
        running = is_background_service_running()
        when = describe_schedule(self.cfg.get("scan_time", "07:00"), schedule_interval_minutes(self.cfg))
        self._set_status(self.win_status, "enabled",
                         f"{when} \u2014 background service "
                         + ("running" if running else "NOT running (starts at next login or Save)"))

    def _refresh_linux_status(self):
        if not sys.platform.startswith("linux"):
            self._set_status(self.linux_status, "na", "not Linux")
            return
        enabled = is_systemd_timer_enabled()
        self._set_status(self.linux_status, "enabled" if enabled else "disabled")

    def on_toggle_linux_timer(self):
        try:
            hour = int(self.hour_var.get())
            minute = int(self.minute_var.get())
        except ValueError:
            hour, minute = 7, 0
        currently = is_systemd_timer_enabled()
        try:
            interval = schedule_interval_minutes(self._collect_config())
            set_systemd_timer_enabled(not currently, hour, minute, interval)
            self._notify_schedule_change(
                "DISABLED" if currently else "ENABLED", "Linux systemd timer",
                describe_schedule(f"{hour:02d}:{minute:02d}", interval),
            )
        except Exception as e:
            messagebox.showerror("Linux scheduling", str(e))
        self._refresh_linux_status()

    def _refresh_macos_status(self):
        if sys.platform != "darwin":
            self._set_status(self.macos_status, "na", "not macOS")
            return
        enabled = is_launchd_job_enabled()
        when = ""
        if enabled:
            try:
                txt = LAUNCHD_PLIST_PATH.read_text()
                h = re.search(r"<key>Hour</key>\s*<integer>(\d+)</integer>", txt)
                m_ = re.search(r"<key>Minute</key>\s*<integer>(\d+)</integer>", txt)
                iv = re.search(r"<key>StartInterval</key>\s*<integer>(\d+)</integer>", txt)
                if iv:
                    when = describe_schedule("", int(iv.group(1)) // 60)
                elif h and m_:
                    when = f"daily at {int(h.group(1)):02d}:{int(m_.group(1)):02d}"
            except OSError:
                pass
        self._set_status(self.macos_status, "enabled" if enabled else "disabled",
                         (f"{when}   " if when else "") + f"(output log: {LAUNCHD_LOG_PATH})")

    def on_toggle_macos_launchd(self):
        try:
            hour = int(self.hour_var.get())
            minute = int(self.minute_var.get())
        except ValueError:
            hour, minute = 7, 0
        currently = is_launchd_job_enabled()
        try:
            interval = schedule_interval_minutes(self._collect_config())
            set_launchd_job_enabled(not currently, hour, minute, interval)
            self._notify_schedule_change(
                "DISABLED" if currently else "ENABLED", "macOS launchd job",
                describe_schedule(f"{hour:02d}:{minute:02d}", interval),
            )
            if not currently:
                self.log(f"macOS background job enabled: "
                         f"{describe_schedule(f'{hour:02d}:{minute:02d}', interval)}, with the saved settings. "
                         f"Folders in Desktop/Documents/cloud storage/external drives need Full Disk Access "
                         f"\u2014 click ? on the macOS tab for how.")
            else:
                self.log("macOS background job disabled.")
        except Exception as e:
            messagebox.showerror("macOS scheduling", str(e))
        self._refresh_macos_status()

    def on_trigger_macos_launchd(self):
        if not is_launchd_job_enabled():
            messagebox.showinfo("macOS scheduling", "Enable the background job first.")
            return
        if not messagebox.askyesno(
            "Run background job now",
            "Starts the background job right now, exactly as launchd will at the scheduled time "
            "(saved settings; real emails; real deletions unless \"Scheduled runs are dry runs\" "
            "is on and saved).\n\nOutput goes to:\n" + str(LAUNCHD_LOG_PATH) + "\n\nContinue?",
            icon="warning", default="no",
        ):
            return
        try:
            trigger_launchd_job_now()
            self.log(f"macOS background job started — follow its output in {LAUNCHD_LOG_PATH}")
        except Exception as e:
            messagebox.showerror("macOS scheduling", str(e))

    # -- config handlers --
    def _collect_config(self):
        try:
            hour = int(self.hour_var.get())
            minute = int(self.minute_var.get())
        except ValueError:
            hour, minute = 7, 0
        return {
            "system_name": self.system_name_var.get().strip(),
            "folder_tree_max_children": int(self.folder_tree_children_var.get() or 5),
            "folder_tree_max_depth": int(self.folder_tree_depth_var.get() or 3),
            "folders": list(self.folder_listbox.get(0, "end")),
            "pc_mode": self.pc_mode_var.get(),
            "max_age_days": int(self.age_var.get() or 42),
            "project_extension_days": int(self.ext_var.get() or 42),
            "cleanup_empty_folders": bool(self.cleanup_empty_var.get()),
            "scan_workers": int(self.scan_workers_var.get() or 4),
            "scan_drives_in_parallel": bool(self.scan_drives_parallel_var.get()),
            "warning_offsets_days": [int(v) for v in self.warn_listbox.get(0, "end")],
            "min_notice_enabled": bool(self.min_notice_enabled_var.get()),
            "min_notice_days": int(self.min_notice_var.get() or 14),
            "smtp_server": self.smtp_server_var.get().strip(),
            "smtp_port": int(self.smtp_port_var.get() or 587),
            "use_ssl": bool(self.use_ssl_var.get()),
            "smtp_user": self.smtp_user_var.get().strip(),
            "smtp_password": self.smtp_password_var.get(),
            "mail_from": self.mail_from_var.get().strip(),
            "mail_to": self.mail_to_var.get().strip(),
            "cc_admin_on_project_emails": bool(self.cc_admin_var.get()),
            "delete_outside_projects": bool(self.delete_outside_var.get()),
            "ignore_unassigned_projects_folders": bool(self.ignore_unassigned_var.get()),
            "excluded_folders": [ln.strip() for ln in self.excluded_text.get("1.0", "end").splitlines()
                                 if ln.strip()],
            "send_admin_summary": bool(self.send_summary_var.get()),
            "admin_summary_mode": next((m_ for m_, lbl in ADMIN_SUMMARY_MODE_LABELS.items()
                                        if lbl == self.summary_mode_var.get()), "news"),
            "admin_summary_weekday": (WEEKDAY_NAMES.index(self.summary_weekday_var.get())
                                      if self.summary_weekday_var.get() in WEEKDAY_NAMES else 0),
            "send_general_folder_emails": bool(self.send_general_var.get()),
            "log_position": self._log_pos,
            "notify_min_enabled": bool(self.notify_min_enabled_var.get()),
            "notify_min_file_size_kb": int(self.notify_min_kb_var.get() or 50),
            "dry_run_sends_email": self.preview_email_var.get() == PREVIEW_EMAIL_LABELS["all"],
            "dry_run_admin_email": self.preview_email_var.get() == PREVIEW_EMAIL_LABELS["admin"],
            "queue_emails_instead_of_sending": bool(self.queue_emails_var.get()),
            "run_at_startup": bool(self.startup_var.get()),
            "scan_time": f"{hour:02d}:{minute:02d}",
            "schedule_mode": self.schedule_mode_var.get(),
            "schedule_interval": int(self.schedule_interval_var.get() or 30),
            "schedule_interval_unit": self.schedule_unit_var.get() or "minutes",
            "scheduled_dry_run": bool(self.scheduled_dry_run_var.get()),
            "paused": bool(self.paused_var.get()),
            "remember": {key: bool(var.get()) for key, var in self.remember_vars.items()},
        }

    def on_save(self):
        cfg = self._collect_config()
        self.cfg = cfg  # keep the real values in memory for this session regardless of "Remember"

        # Tabs with "Remember" unticked are reset to defaults before writing to disk,
        # so nothing from them survives to the next launch.
        persisted = dict(cfg)
        unremembered = []
        for tab, keys in REMEMBER_TAB_KEYS.items():
            if not cfg["remember"].get(tab, True):
                unremembered.append(REMEMBER_TAB_LABELS[tab])
                for key in keys:
                    persisted[key] = copy.deepcopy(DEFAULT_CONFIG[key])
        save_config(persisted)
        self._refresh_password_storage_label()

        note = ""
        if winreg is not None:
            try:
                was_enabled = is_startup_enabled()
                set_startup_enabled(cfg["run_at_startup"])
                if was_enabled != bool(cfg["run_at_startup"]):
                    self._notify_schedule_change(
                        "ENABLED" if cfg["run_at_startup"] else "DISABLED", "Windows background service",
                        describe_schedule(cfg["scan_time"], schedule_interval_minutes(cfg)),
                    )
                if cfg["run_at_startup"]:
                    if not is_background_service_running():
                        start_background_service_now()
                        note += ("\n\nWindows background service started — it keeps running after you "
                                 "close this window, and starts again at every login.")
                    else:
                        note += "\n\nWindows background service is running (picks up these settings)."
                elif is_background_service_running():
                    note += "\n\nWindows background service will stop within a minute."
            except (RuntimeError, OSError) as e:
                note = f"\n\nNote: {e}"
        # An enabled launchd/systemd job has the time baked into its own file;
        # rewrite it so a changed scan time actually takes effect.
        hour, minute = (int(x) for x in cfg["scan_time"].split(":"))
        interval = schedule_interval_minutes(cfg)
        when = describe_schedule(cfg["scan_time"], interval)
        try:
            if sys.platform == "darwin" and is_launchd_job_enabled():
                set_launchd_job_enabled(True, hour, minute, interval)
                note += f"\n\nmacOS background job updated: {when}."
                self._refresh_macos_status()
            elif sys.platform.startswith("linux") and is_systemd_timer_enabled():
                set_systemd_timer_enabled(True, hour, minute, interval)
                note += f"\n\nsystemd timer updated: {when}."
        except Exception as e:
            note += f"\n\nWARNING: could not update the background schedule: {e}"
        if unremembered:
            note += f"\n\nNot remembered (will reset next launch): {', '.join(unremembered)}"
            schedule_active = (
                (winreg is not None and cfg.get("run_at_startup"))
                or (sys.platform == "darwin" and is_launchd_job_enabled())
                or (sys.platform.startswith("linux") and is_systemd_timer_enabled())
            )
            if schedule_active:
                note += ("\n\nWARNING: automatic runs are switched on and use the SAVED settings \u2014 "
                         "for the tabs above they will use the defaults (e.g. no watched folders or "
                         "no email settings). Tick \"Remember tab settings\" there if scheduled runs should use them.")
        self._refresh_all_statuses()
        messagebox.showinfo("Saved", f"Settings saved to:\n{CONFIG_PATH}{note}")

    def _init_log_styles(self, w):
        """Colors/bold for the Log and Results text (see style_log_line).
        Created in priority order: later tags win where they overlap."""
        from tkinter import font as tkfont
        try:
            base = tkfont.nametofont(w.cget("font"))
        except tk.TclError:
            base = tkfont.nametofont("TkFixedFont")
        bold = base.copy()
        bold.configure(weight="bold")
        title = base.copy()
        title.configure(weight="bold", size=(base.cget("size") + 2) if base.cget("size") > 0
                        else base.cget("size") - 2)
        italic = base.copy()
        italic.configure(slant="italic")
        self._log_fonts = getattr(self, "_log_fonts", []) + [bold, title, italic]  # keep alive
        w.tag_configure("lg_sep", foreground="#b0b8c4")
        w.tag_configure("lg_title", foreground="#1f3a5f", font=title)
        w.tag_configure("lg_subhead", foreground="#1f3a5f", font=bold)
        w.tag_configure("lg_entity", foreground="#111827", font=bold, spacing1=6)
        w.tag_configure("lg_info", foreground="#00796b")
        w.tag_configure("lg_dim", foreground="#8a94a3")
        w.tag_configure("lg_note", foreground="#5b6b8c", font=italic)
        w.tag_configure("lg_key", foreground="#4b5563")
        w.tag_configure("lg_bold", font=bold)
        w.tag_configure("lg_folder", foreground="#374151")
        w.tag_configure("lg_green", foreground="#2e7d32")
        w.tag_configure("lg_ok", foreground="#2e7d32", font=bold)
        w.tag_configure("lg_orange", foreground="#c46a12")
        w.tag_configure("lg_red", foreground="#c62828")
        w.tag_configure("lg_green_b", foreground="#2e7d32", font=bold)
        w.tag_configure("lg_orange_b", foreground="#c46a12", font=bold)
        w.tag_configure("lg_red_b", foreground="#c62828", font=bold)
        w.tag_configure("lg_warn", foreground="#c46a12", font=bold)
        w.tag_configure("lg_error", foreground="#c62828", font=bold)
        w.tag_configure("lg_unassigned", foreground="#7b3fa0")
        w.tag_configure("lg_path", foreground="#8a94a3")
        w.tag_configure("lg_email", foreground="#1a5fb4", font=bold)

    def _insert_styled(self, w, text):
        """Appends plain text to a Text widget, coloring it line by line."""
        for line in text.split("\n"):
            start = w.index("end-1c")
            w.insert("end", line + "\n")
            for s_, e_, tag in style_log_line(line):
                if e_ > s_:
                    w.tag_add(tag, f"{start}+{s_}c", f"{start}+{e_}c")

    def log(self, text):
        self.log_widget.configure(state="normal")
        self._insert_styled(self.log_widget, text)
        self.log_widget.see("end")
        self.log_widget.configure(state="disabled")

    def _help_button(self, parent, key):
        """A small, square-ish "?" button that prints HELP_TEXTS[key] into the Log."""
        # Not a ttk.Button: native macOS buttons have a minimum width, so even
        # width=1 comes out as a wide pill. A fixed-size frame with a label
        # inside gives a real square, in the system colors (dark mode too).
        from tkinter import font as tkfont
        f = tkfont.nametofont("TkDefaultFont")
        side = f.metrics("linespace") + 6
        box = tk.Frame(parent, width=side, height=side, highlightthickness=1,
                       highlightbackground="#a8a8a8", highlightcolor="#a8a8a8", bd=0, cursor="hand2")
        box.pack_propagate(False)
        box.grid_propagate(False)
        bold = f.copy()
        bold.configure(weight="bold")
        label = tk.Label(box, text="?", font=bold, padx=0, pady=0, bd=0, cursor="hand2")
        label.pack(fill="both", expand=True)
        box._help_font = bold  # keep a reference
        normal_fg = label.cget("fg")

        def click(_e=None):
            self.show_help(key)

        def hover(on):
            box.configure(highlightbackground="#4a90d9" if on else "#a8a8a8")
            label.configure(fg="#4a90d9" if on else normal_fg)

        for w in (box, label):
            w.bind("<Button-1>", click)
            w.bind("<Enter>", lambda _e: hover(True))
            w.bind("<Leave>", lambda _e: hover(False))
        return box

    def _init_help_tags(self):
        """Styles for the "?" explanations in the Log: bold title,
        small bold headings, indented paragraphs and hanging-indent bullets."""
        from tkinter import font as tkfont
        w = self.log_widget
        try:
            base = tkfont.nametofont(w.cget("font"))
        except tk.TclError:
            base = tkfont.nametofont("TkFixedFont")
        title_font = base.copy()
        title_font.configure(weight="bold", size=base.cget("size") + 2 if base.cget("size") > 0
                             else base.cget("size") - 2)
        head_font = base.copy()
        head_font.configure(weight="bold")
        self._help_fonts = (title_font, head_font)  # keep references alive
        green = "#3d8b37"  # Mastodon (Fiji tracking app) green, darkened a little for readability
        w.tag_configure("help_title", font=title_font, lmargin1=8, lmargin2=8, spacing3=4)
        w.tag_configure("help_p", foreground=green, lmargin1=20, lmargin2=20, spacing3=4)
        w.tag_configure("help_h", foreground=green, font=head_font, lmargin1=20, lmargin2=20,
                        spacing1=6, spacing3=2)
        # hanging indent: wrapped bullet lines line up with the text, not the bullet
        w.tag_configure("help_b", foreground=green, lmargin1=32,
                        lmargin2=32 + base.measure("\u2022  "), spacing3=2)

    def show_help(self, key):
        """Writes a help text into the Log — styled, with an empty line before
        and after — and brings the Log tab to the front."""
        entry = HELP_TEXTS.get(key)
        if not entry:
            return
        try:
            self._log_notebook.select(self._log_tab)
        except (AttributeError, tk.TclError):
            pass
        w = self.log_widget
        w.configure(state="normal")
        w.insert("end", "\n")
        w.insert("end", f"\u24d8  {entry['title']}\n", "help_title")
        blocks = entry["blocks"]() if callable(entry["blocks"]) else entry["blocks"]
        for kind, text in blocks:
            if kind == "h":
                w.insert("end", text + "\n", "help_h")
            elif kind == "b":
                w.insert("end", f"\u2022  {text}\n", "help_b")
            else:
                w.insert("end", text + "\n", "help_p")
        w.insert("end", "\n")
        w.see("end")
        w.configure(state="disabled")

    def on_clear_log(self):
        self.log_widget.configure(state="normal")
        self.log_widget.delete("1.0", "end")
        self.log_widget.configure(state="disabled")

    def on_export_log(self):
        """Saves exactly what's currently shown in the Log tab — the whole
        scrollback, however many runs it spans since it was last cleared —
        as a plain-text file in the Logs folder next to the tool. Manual
        only, same as the Visualization tab's export button; the GUI no
        longer auto-exports this on every run (headless runs — the
        scheduled service, --run from the command line — still do, since
        they have no button to click)."""
        text = self.log_widget.get("1.0", "end").rstrip("\n")
        if not text.strip():
            messagebox.showinfo("Nothing to export", "The log is empty.")
            return
        path = export_run_log(text, dry_run=self._last_run_was_dry_run)
        if path:
            self.log(f"Log exported to {path}")
            messagebox.showinfo("Exported", f"Saved to:\n{path}")
        else:
            messagebox.showerror(
                "Export failed",
                "Could not write the log file — check permissions on the Logs "
                "folder next to the Cleanup tool.",
            )

    def _show_results_placeholder(self):
        w = self.results_widget
        w.configure(state="normal")
        w.delete("1.0", "end")
        w.insert("end", "Run a scan (Preview or Run Now) to see results here.\n")
        w.configure(state="disabled")

    def _render_results(self, run_data=None):
        """
        Fills the Results tab with the per-entity folder-breakdown trees
        and the final CLEANUP RUN SUMMARY — kept
        separate from the Log tab, which is scan progress only. Rebuilt
        fresh each time from run_data (cached in self._last_run_data so
        _on_results_children_change() can redraw at a different subfolder
        count afterward, no rescan) — same pattern as the Visualization
        tab's Depth/Subfolders controls.
        """
        if run_data is not None:
            self._last_run_data = run_data
        run_data = self._last_run_data

        w = self.results_widget
        w.configure(state="normal")
        w.delete("1.0", "end")

        if not run_data or not run_data.get("reports"):
            w.insert("end", "Nothing scanned this run.\n")
            w.configure(state="disabled")
            return

        try:
            max_children = int(self.results_children_var.get())
        except (ValueError, tk.TclError):
            max_children = int(self.cfg.get("folder_tree_max_children", 5))
        max_depth = int(self.cfg.get("folder_tree_max_depth", 3))

        parts = []
        for entity_name, folders, folder_trees in run_data["folder_trees_by_entity"]:
            breakdown = build_folder_breakdown_text(folder_trees, folders, max_children, max_depth)
            if breakdown:
                parts.append(
                    f"--- {entity_name} ---\n"
                    "Folder breakdown (files already past the age threshold):\n" + breakdown
                )

        summary_text = build_summary_text(run_data["reports"], run_data["max_age_days"], run_data["system_name"],
                                          run_data.get("delete_outside_projects"),
                                          min_kb=run_data.get("notify_min_kb", 0),
                                          dry_run=run_data.get("dry_run", False),
                                          rule=run_data.get("retention_rule"))
        if run_data.get("excluded_reports"):
            summary_text += "\n\n" + _excluded_section_text(run_data["excluded_reports"])
        parts.append(summary_text)

        self._insert_styled(w, "\n\n".join(parts))
        w.configure(state="disabled")

    def _on_results_children_change(self):
        """Redraws the Results tab at the subfolder count currently in the
        spinbox, from the last run's already-scanned data — no rescan."""
        if self._last_run_data:
            self._render_results()

    def on_export_results(self):
        """Saves exactly what's currently shown in the Results tab — this
        subfolder count, this data — as a plain-text file in the Logs
        folder. Manual only, same as the Log and Visualization tabs."""
        if not self._last_run_data or not self._last_run_data.get("reports"):
            messagebox.showinfo("Nothing to export", "Run a scan first (Preview or Run Now).")
            return
        text = self.results_widget.get("1.0", "end").rstrip("\n")
        path = export_run_log(text, dry_run=self._last_run_was_dry_run)
        if path:
            self.log(f"Results exported to {path}")
            messagebox.showinfo("Exported", f"Saved to:\n{path}")
        else:
            messagebox.showerror(
                "Export failed",
                "Could not write the results file — check permissions on the Logs "
                "folder next to the Cleanup tool.",
            )

    def _init_viz_tags(self):
        """Color tags for the Visualization tab — plain tkinter.Text tags,
        no extra packages. Matches the green/orange/red = current/upcoming/
        overdue scheme from the folder-breakdown tree elsewhere."""
        mono_bold = ("Consolas", 10, "bold") if sys.platform == "win32" else ("Menlo", 11, "bold")
        t = self.viz_widget
        t.tag_configure("header", foreground="#d8dee9", font=mono_bold)
        t.tag_configure("folder", foreground="#7aa2f7")
        t.tag_configure("green", foreground="#4fd67a")
        t.tag_configure("magenta", foreground=EXCLUDED_COLOR)
        t.tag_configure("leg_magenta", foreground=EXCLUDED_COLOR, font=mono_bold)
        t.tag_configure("orange", foreground="#f5a742")
        t.tag_configure("red", foreground="#ff6b6b")
        t.tag_configure("dim", foreground="#2a323c")
        t.tag_configure("leg_green", foreground="#4fd67a", font=mono_bold)
        t.tag_configure("leg_orange", foreground="#f5a742", font=mono_bold)
        t.tag_configure("leg_red", foreground="#ff6b6b", font=mono_bold)
        t.tag_configure("meta", foreground="#8b96a5")

    def _show_viz_placeholder(self):
        t = self.viz_widget
        t.configure(state="normal")
        t.delete("1.0", "end")
        t.insert("end", "Run a scan (Preview or Run Now) to see the colored folder breakdown here.\n", "meta")
        t.configure(state="disabled")

    VIZ_ALL_LABEL = "All folders"

    def _refresh_viz_user_list(self):
        """Refills the User dropdown from the last scan's PROJECTS owners,
        keeping the current selection if that owner is still there."""
        values = [self.VIZ_ALL_LABEL] + sorted(self._last_owner_trees, key=str.lower)
        self.viz_user_combo.configure(values=values)
        if self.viz_user_var.get() not in values:
            self.viz_user_var.set(self.VIZ_ALL_LABEL)

    def _viz_selected_owner(self):
        sel = self.viz_user_var.get()
        return sel if sel in self._last_owner_trees else None

    def _current_viz_trees(self):
        owner = self._viz_selected_owner()
        return self._last_owner_trees[owner] if owner else self._last_status_trees

    def _viz_step_user(self, delta):
        """◀ / ▶: move to the previous/next owner (wraps around; skips
        "All folders" once you're browsing users, unless there are none)."""
        owners = sorted(self._last_owner_trees, key=str.lower)
        if not owners:
            return
        current = self._viz_selected_owner()
        if current is None:
            new = owners[0] if delta > 0 else owners[-1]
        else:
            new = owners[(owners.index(current) + delta) % len(owners)]
        self.viz_user_var.set(new)
        self._render_visualization()

    def _update_viz_user_info(self):
        owner = self._viz_selected_owner()
        owners = sorted(self._last_owner_trees, key=str.lower)
        if owner:
            trees = self._last_owner_trees[owner].values()
            total = sum(n.size for n in trees)
            warn = sum(n.warning_size for n in trees)
            over = sum(n.overdue_size for n in trees)
            self.viz_user_info.configure(
                text=f"{owners.index(owner) + 1} of {len(owners)}  —  {_bytes_fmt(total)} total, "
                     f"{_bytes_fmt(warn)} {upcoming_label()}, {_bytes_fmt(over)} {due_label()}"
            )
        else:
            self.viz_user_info.configure(text=f"{len(owners)} PROJECTS user(s) found" if owners else "")

    def _render_visualization(self, status_trees=None, owner_trees=None):
        """
        Fills the Visualization tab with a colored, indented tree of every
        watched root's folder sizes — green/orange/red bars for
        current/upcoming/overdue bytes, built from the same _FolderNode
        status trees run_cleanup() already computes for free during the
        scan. Called on the main thread after a run finishes (dry or real),
        passing the fresh status_trees — which also gets cached in
        self._last_status_trees so _on_viz_control_change() can redraw at a
        different depth afterward without a rescan. Called with no argument
        by that depth change to redraw the cached data.
        """
        if status_trees is not None:
            self._last_status_trees = status_trees
            self._last_owner_trees = owner_trees or {}
            self._refresh_viz_user_list()
        status_trees = self._current_viz_trees()
        self._update_viz_user_info()

        t = self.viz_widget
        t.configure(state="normal")
        t.delete("1.0", "end")

        if not status_trees or not any(node.size for node in status_trees.values()):
            msg = (f"The folder for {self._viz_selected_owner()} is empty.\n" if self._viz_selected_owner()
                   else "Nothing scanned this run (or every watched folder was empty).\n")
            t.insert("end", msg, "meta")
            t.configure(state="disabled")
            return

        try:
            max_children = int(self.viz_children_var.get())
        except (ValueError, tk.TclError):
            max_children = int(self.cfg.get("folder_tree_max_children", 5))
        try:
            max_depth = int(self.viz_depth_var.get())
        except (ValueError, tk.TclError):
            max_depth = int(self.cfg.get("folder_tree_max_depth", 3))

        owner = self._viz_selected_owner()
        if owner:
            self._insert_viz_owner_info(owner)
        # legend in the actual bar colors (colored swatch + colored label)
        t.insert("end", "  ", "header")
        legend = [("leg_green", "Not scheduled for deletion"), ("leg_orange", upcoming_label()), ("leg_red", due_label())]
        if any(n.excluded for n in status_trees.values()):
            legend.append(("leg_magenta", "Excluded (never deleted)"))
        for tag, label in legend:
            t.insert("end", "\u2588\u2588 " + label, tag)
            t.insert("end", "     ", "header")
        t.insert("end", "\n\n", "header")

        roots = sorted(status_trees.items(), key=lambda kv: kv[1].size, reverse=True)
        global_max = max((node.size for _, node in roots), default=1) or 1
        for root_name, node in roots:
            if node.size <= 0:
                continue
            self._insert_viz_node(root_name, node, 0, max_children, max_depth, global_max)

        t.configure(state="disabled")

    def _insert_viz_owner_info(self, owner):
        """Two concise lines above a single user's tree: system / deletion age
        (as of the last scan) and that user's notification history (read
        fresh, so a reset shows up immediately)."""
        t = self.viz_widget
        meta = getattr(self, "_last_viz_meta", None) or {}
        system = meta.get("system_name") or self.cfg.get("system_name", "")
        age = meta.get("max_age_days") or self.cfg.get("max_age_days")
        first = f"  {system}  \u00b7  " if system else "  "
        t.insert("end", first, "header")
        rule = meta.get("retention_rule") or f"deletes files older than {age} days"
        t.insert("end", f"{rule}\n", "meta")

        if owner.endswith(" (excluded)"):
            t.insert("end", "  Excluded folder: ", "meta")
            t.insert("end", "never deleted, no emails (General tab \u2192 Excluded folders)\n\n", "magenta")
            return
        counts = summarize_warning_history(self._last_owner_trees.get(owner, {}).keys())
        if counts:
            parts = [f"{'final notice' if k == 0 else f'{k}-day warning'} \u00d7{n}"
                     for k, n in sorted(counts.items(), key=lambda kv: -kv[0])]
            history = " \u00b7 ".join(parts)
        else:
            history = "none yet"
        t.insert("end", "  Notifications sent: ", "meta")
        t.insert("end", history + "\n\n", "orange" if counts else "meta")

    def _on_viz_control_change(self):
        """Redraws the Visualization tab at the depth currently in the
        spinbox, from the last run's already-scanned data — no rescan."""
        if self._last_status_trees:
            self._render_visualization()

    def on_export_visualization(self):
        """Saves exactly what's currently shown in the Visualization tab —
        this depth, this user selection, this data — as a self-contained HTML file in the Logs
        folder next to the tool. Manual only: never runs on its own."""
        if not self._last_status_trees:
            messagebox.showinfo("Nothing to export", "Run a scan first (Preview or Run Now).")
            return
        try:
            depth = int(self.viz_depth_var.get())
        except (ValueError, tk.TclError):
            depth = int(self.cfg.get("folder_tree_max_depth", 3))
        try:
            max_children = int(self.viz_children_var.get())
        except (ValueError, tk.TclError):
            max_children = int(self.cfg.get("folder_tree_max_children", 5))

        path = export_visualization_html(
            self._current_viz_trees(), max_children, depth, dry_run=self._last_run_was_dry_run,
            label=self._viz_selected_owner(),
        )
        if path:
            self.log(f"Visualization exported to {path}")
            messagebox.showinfo("Exported", f"Saved to:\n{path}")
        else:
            messagebox.showerror(
                "Export failed",
                "Could not write the visualization file — check permissions on the Logs "
                "folder next to the Cleanup tool.",
            )

    def _insert_viz_node(self, label, node, depth, max_children, max_depth, global_max, bar_width=28):
        t = self.viz_widget
        indent = "  " * depth
        name_width = max(4, 34 - depth * 2)
        name = label if len(label) <= name_width else label[: name_width - 1] + "…"
        t.insert("end", f"{indent}{name:<{name_width}} ", "folder")

        used_frac, safe_frac, warn_frac, over_frac = _viz_size_split(
            node.size, node.overdue_size, node.warning_size, global_max
        )
        used = max(1, round(used_frac * bar_width)) if node.size > 0 else 0
        if used > 0:
            safe_chars = round(safe_frac * bar_width)
            warn_chars = round(warn_frac * bar_width)
            over_chars = max(0, used - safe_chars - warn_chars)
            # rounding can leave the three segments off by a char or two;
            # nudge the largest segment so they still add up to `used`.
            diff = used - (safe_chars + warn_chars + over_chars)
            if diff:
                biggest = max((safe_chars, "s"), (warn_chars, "w"), (over_chars, "o"))[1]
                if biggest == "s":
                    safe_chars += diff
                elif biggest == "w":
                    warn_chars += diff
                else:
                    over_chars += diff
        else:
            safe_chars = warn_chars = over_chars = 0

        if safe_chars > 0:
            t.insert("end", "█" * safe_chars, "magenta" if node.excluded else "green")
        if warn_chars > 0:
            t.insert("end", "█" * warn_chars, "orange")
        if over_chars > 0:
            t.insert("end", "█" * over_chars, "red")
        empty_chars = bar_width - used
        if empty_chars > 0:
            t.insert("end", "░" * empty_chars, "dim")

        t.insert("end", f"  {_bytes_fmt(node.size)}", "meta")
        t.insert("end", f"  ({node.count:,} file(s))\n", "meta")

        if depth < max_depth and node.children:
            children = sorted(node.children.items(), key=lambda kv: kv[1].size, reverse=True)
            shown, rest = children[:max_children], children[max_children:]
            for child_name, child_node in shown:
                self._insert_viz_node(child_name, child_node, depth + 1, max_children, max_depth,
                                       global_max, bar_width)
            if rest:
                rest_size = sum(c.size for _, c in rest)
                rest_count = sum(c.count for _, c in rest)
                t.insert(
                    "end",
                    "  " * (depth + 1)
                    + f"... and {len(rest)} more subfolder(s)  ({_bytes_fmt(rest_size)}, {rest_count} file(s))\n",
                    "meta",
                )

    def _refresh_pause_button(self):
        if self.paused_var.get():
            self.pause_button.configure(text="\u25b6 Resume Auto Runs")
        else:
            self.pause_button.configure(text="\u23f8 Pause Auto Runs")

    def _notify_schedule_change(self, event, backend, schedule_desc=None):
        """Emails the admin that scheduled runs were enabled/disabled/paused/
        resumed — in the background, so the window never waits on SMTP."""
        saved = load_config()
        onscreen = self._collect_config()
        if not onscreen.get("mail_to", "").strip():
            self.log(f"Scheduled runs {event.lower()} \u2014 no admin address set, so no notice was emailed.")
            return
        send_cfg = dict(saved)
        for key in ("smtp_server", "smtp_port", "use_ssl", "smtp_user", "smtp_password", "mail_from",
                    "mail_to", "queue_emails_instead_of_sending"):
            send_cfg[key] = onscreen.get(key, saved.get(key))
        subject, body, html_body = build_schedule_change_email(saved, event, backend, schedule_desc)

        def worker():
            try:
                dispatch_email(send_cfg, subject=subject, body=body, html_body=html_body)
                self.after(0, self.log, f"Admin notified: scheduled runs {event.lower()}.")
            except Exception as e:
                self.after(0, self.log, f"WARNING: could not email the admin about scheduled runs "
                                        f"being {event.lower()}: {e}")

        threading.Thread(target=worker, daemon=True).start()

    def on_toggle_pause(self):
        # Reads/writes just the "paused" field directly against what's on disk right now,
        # rather than going through the full Save Settings flow — so this is instant and
        # never accidentally persists other unsaved edits sitting in the form.
        disk_cfg = load_config()
        new_paused = not disk_cfg.get("paused", False)
        disk_cfg["paused"] = new_paused
        save_config(disk_cfg)
        self.paused_var.set(new_paused)
        self.cfg["paused"] = new_paused
        self._refresh_pause_button()
        self._refresh_all_statuses()
        state_word = "PAUSED" if new_paused else "RESUMED"
        self.log(f"Automatic (scheduled/background) runs {state_word}. Manual Run Now still works regardless.")
        self._notify_schedule_change(state_word, "pause button")

    def on_test_email(self):
        cfg = self._collect_config()
        if not cfg["mail_to"].strip():
            messagebox.showwarning("No recipient", "Enter an admin address first.")
            return

        self.log(f"Sending test email to {cfg['mail_to']} via {cfg['smtp_server']}:{cfg['smtp_port']} ...")

        def worker():
            try:
                send_test_email(cfg)
                self.after(0, self.log, "Test email sent successfully.")
            except Exception as e:
                self.after(0, self.log, f"Test email FAILED: {e}")
                self.after(0, messagebox.showerror, "Test email failed", str(e))

        threading.Thread(target=worker, daemon=True).start()

    def on_test_owner_emails(self):
        cfg = self._collect_config()
        if not cfg["folders"]:
            messagebox.showwarning("No folders", "Add a General folder first.")
            return

        owners = [e for e in discover_entities(cfg) if e["email"]]
        if not owners:
            messagebox.showinfo(
                "No owners found",
                "No auto-detected \"PROJECTS\" subfolder was found with a subfolder "
                "named like an email address.",
            )
            return

        if not messagebox.askyesno(
            "Confirm test emails",
            f"This will send a real test email to {len(owners)} address(es) found under "
            f"auto-detected PROJECTS folder(s) — one per owner folder. No files will be "
            f"touched.\n\nContinue?",
        ):
            return

        self.log(f"Sending test notifications to {len(owners)} PROJECTS owner(s)...")

        def worker():
            send_test_emails_to_owners(cfg, log=lambda msg: self.after(0, self.log, msg))

        threading.Thread(target=worker, daemon=True).start()

    def _refresh_queue_status(self):
        count = len(load_mail_queue())
        self.queue_status_var.set(f"Queue: {count} pending message(s)" if count else "Queue: empty")

    def on_export_mail_queue(self):
        count = len(load_mail_queue())
        if not count:
            messagebox.showinfo("Queue is empty", "There are no queued messages to export.")
            return
        path = filedialog.asksaveasfilename(
            title="Export Mail Queue",
            defaultextension=".json",
            initialfile="mail_queue_export.json",
            filetypes=[("JSON", "*.json")],
        )
        if not path:
            return
        try:
            n = export_mail_queue(path)
            messagebox.showinfo("Exported", f"Exported {n} queued message(s) to:\n{path}")
        except Exception as e:
            messagebox.showerror("Export failed", str(e))

    def on_import_mail_queue(self):
        path = filedialog.askopenfilename(title="Import Mail Queue", filetypes=[("JSON", "*.json")])
        if not path:
            return
        try:
            n = import_mail_queue(path)
            self._refresh_queue_status()
            messagebox.showinfo("Imported", f"Imported {n} message(s) into the local queue.")
        except Exception as e:
            messagebox.showerror("Import failed", str(e))

    def on_send_mail_queue(self):
        cfg = self._collect_config()
        count = len(load_mail_queue())
        if not count:
            messagebox.showinfo("Queue is empty", "There are no queued messages to send.")
            return
        if not messagebox.askyesno(
            "Confirm send",
            f"This will attempt to send all {count} queued message(s) using this machine's "
            f"SMTP settings. Anything that fails stays queued for a later retry.\n\nContinue?",
        ):
            return

        self.log(f"Sending {count} queued message(s)...")

        def worker():
            send_mail_queue(cfg, log=lambda msg: self.after(0, self.log, msg))
            self.after(0, self._refresh_queue_status)

        threading.Thread(target=worker, daemon=True).start()

    def on_run(self, dry_run):
        if getattr(self, "_ic_pending", None):
            self.on_initial_cleanup_cancel()
        cfg = self._collect_config()
        if not cfg["folders"]:
            messagebox.showwarning("Nothing to scan", "Add a general folder first.")
            return
        if not dry_run:
            scope = ("ALL overdue files in the General folders, INCLUDING files outside PROJECTS folders"
                     if cfg.get("delete_outside_projects", False)
                     else "overdue files inside PROJECTS folders only (everything else is only reported)")
            if not messagebox.askyesno(
                "Confirm run",
                "This will send any due warning emails, delete " + scope
                + ", and update the saved warning history.\n\nContinue?",
            ):
                return
            if cfg.get("delete_outside_projects", False):
                folders = "\n".join(f"  • {f}" for f in cfg["folders"])
                if not messagebox.askyesno(
                    "Deleting outside PROJECTS folders",
                    "WARNING: this run also deletes files OUTSIDE the PROJECTS folders — any file "
                    "past the deletion age anywhere in:\n\n" + folders
                    + "\n\nAre you sure you want to continue?",
                    icon="warning", default="no",
                ):
                    return
        elif cfg.get("dry_run_sends_email", False):
            if not messagebox.askyesno(
                "Confirm test run",
                "This preview will send real warning/summary emails (to owners and the "
                "admin address) to test delivery. No files will be deleted.\n\nContinue?",
            ):
                return

        self._launch_run(cfg, dry_run)

    def _launch_run(self, cfg, dry_run, after=None):
        """Runs run_cleanup in the background and shows the results; `after`
        (optional) is called with run_data on the main thread when done."""
        def set_run_buttons(enabled):
            for b in (self.preview_btn, self.run_btn):
                b.state(["!disabled"] if enabled else ["disabled"])

        set_run_buttons(False)  # one run at a time from this window

        def worker():
            def progress_callback(current, total, name):
                self.after(0, self._update_progress, current, total, name)

            try:
                run_data = run_cleanup(
                    cfg, log=lambda msg: self.after(0, self.log, msg),
                    results_log=lambda msg: None,  # Results tab is rebuilt fresh from run_data below instead
                    dry_run=dry_run, progress_callback=progress_callback, auto_export=True,
                )
            except Exception as e:
                self.after(0, self.log, f"ERROR during run: {e}")
                self.after(0, set_run_buttons, True)
                return
            self.after(0, set_run_buttons, True)
            self.after(0, self._progress_done)
            self.after(0, setattr, self, "_last_run_was_dry_run", dry_run)
            self.after(0, setattr, self, "_last_viz_meta", {
                "system_name": run_data.get("system_name", ""),
                "max_age_days": run_data.get("max_age_days"),
                "retention_rule": run_data.get("retention_rule"),
            })
            self.after(0, self._render_visualization, run_data["status_trees"],
                       run_data.get("owner_status_trees", {}))
            self.after(0, self._render_results, run_data)
            if after:
                self.after(0, after, run_data)

        self._update_progress(0, 0, "")
        threading.Thread(target=worker, daemon=True).start()

    def on_initial_cleanup(self):
        """One-time cleanup when starting on drives with old data: everything
        past the retention period in email-named user folders is deleted right
        away \u2014 no warnings, no final notice. A preview runs first; then the
        button turns into a red DELETE button (with Cancel), so the Results and
        Visualization tabs can be checked before confirming by typing DELETE."""
        cfg = self._collect_config()
        if not cfg["folders"]:
            messagebox.showwarning("Nothing to scan", "Add a general folder first.")
            return
        mode = pc_mode(cfg)
        what = ("files older than {} days".format(cfg.get("max_age_days")) if mode == "acquisition"
                else "PROJECT folders past their retention period")
        if not messagebox.askyesno(
            "Initial cleanup",
            f"Initial cleanup deletes ALL {what} in the email-named user folders inside PROJECTS "
            "folders RIGHT AWAY \u2014 without any warning email or final notice. Users get one email "
            "that their data has been deleted.\n\n"
            "Other folders are not touched. Data that is not past its date yet is handled as usual "
            "(warnings, then deletion).\n\nFirst, a preview shows exactly what would be deleted. "
            "Nothing is deleted yet. Continue to the preview?",
            icon="warning", default="no",
        ):
            return
        preview_cfg = dict(cfg, _initial_cleanup=True, dry_run_sends_email=False, dry_run_admin_email=False)

        def after_preview(run_data):
            owners = [r for r in run_data.get("reports", []) if r.get("owner_email") and r.get("due_count")]
            n_files = sum(r["due_count"] for r in owners)
            n_size = sum(r["due_size"] for r in owners)
            n_proj = sum(len([u for u in (r.get("project_units") or []) if u.get("status") == "due"])
                         for r in owners)
            if not owners:
                self.log("Initial cleanup: nothing is past the retention period in the user folders "
                         "\u2014 nothing to delete.")
                return
            unit = (f"{n_proj} PROJECT folder(s) ({n_files:,} files)" if mode == "processing"
                    else f"{n_files:,} file(s)")
            self._ic_pending = {"cfg": dict(cfg, _initial_cleanup=True), "unit": unit, "size": n_size,
                                "users": len(owners), "folders": list(cfg["folders"])}
            self.log(f"Initial cleanup preview: {unit}, {_bytes_fmt(n_size)}, in {len(owners)} user folder(s) "
                     "would be deleted. Check the Results and Visualization tabs, then click the red "
                     "DELETE button on the Scheduling tab \u2014 or Cancel.")
            self._arm_initial_cleanup(True)

        self._launch_run(preview_cfg, dry_run=True, after=after_preview)

    def _arm_initial_cleanup(self, on):
        if on:
            self._ic_btn.pack_forget()
            self._ic_delete.pack(side="left", padx=(8, 0), before=self._ic_help)
            self._ic_cancel.pack(side="left", padx=(6, 0), before=self._ic_help)
        else:
            self._ic_pending = None
            self._ic_delete.pack_forget()
            self._ic_cancel.pack_forget()
            self._ic_btn.pack(side="left", padx=(8, 0), before=self._ic_help)

    def on_initial_cleanup_cancel(self):
        if self._ic_pending:
            self.log("Initial cleanup cancelled \u2014 nothing was deleted.")
        self._arm_initial_cleanup(False)

    def on_initial_cleanup_delete(self):
        from tkinter import simpledialog
        p = self._ic_pending
        if not p:
            self._arm_initial_cleanup(False)
            return
        answer = simpledialog.askstring(
            "Confirm initial cleanup",
            f"Delete {p['unit']}, {_bytes_fmt(p['size'])}, in {p['users']} user folder(s) NOW, without "
            "warning the users?\n\nWatched folders:\n"
            + "\n".join(f"  \u2022 {f}" for f in p["folders"])
            + "\n\nThis cannot be undone. Type DELETE to confirm:",
            parent=self,
        )
        if (answer or "").strip() != "DELETE":
            self.log("Initial cleanup not confirmed \u2014 nothing was deleted. The red DELETE button stays "
                     "until you click Cancel.")
            return
        self.log("Initial cleanup confirmed \u2014 deleting now.")
        cfg = p["cfg"]
        self._arm_initial_cleanup(False)
        self._launch_run(cfg, dry_run=False)

    def _poll_scheduled(self):
        """Every SCHEDULED_POLL_MS: copy new lines from the scheduled-run log
        files into the Log tab (blue, "[scheduled]"), show whether a
        scheduled run is in progress, and refresh Results/Visualization
        once it has finished."""
        import time as _time
        try:
            new_lines = []
            for path in SCHEDULED_LOG_PATHS:
                try:
                    size = path.stat().st_size
                except OSError:
                    continue
                offset = self._sched_offsets.get(path, 0)
                if size < offset:  # file was truncated / replaced
                    offset = 0
                if size == offset:
                    continue
                with open(path, "rb") as f:
                    f.seek(offset)
                    chunk = f.read(size - offset)
                self._sched_offsets[path] = size
                text = self._sched_partial.get(path, "") + chunk.decode("utf-8", errors="replace")
                lines = text.split("\n")
                self._sched_partial[path] = lines.pop()  # incomplete last line, kept for next time
                new_lines += [ln.rstrip("\r") for ln in lines]

            if new_lines:
                w = self.log_widget
                w.configure(state="normal")
                for ln in new_lines:
                    w.insert("end", f"[scheduled] {ln}\n", "scheduled")
                w.see("end")
                w.configure(state="disabled")
                self._sched_last_line = _time.time()
                # Only an actual run triggers the "finished" message + refresh —
                # not e.g. "Background service started" or "tool is paused".
                if any(ln.startswith("Scanning ") or "Scheduled scan starting" in ln for ln in new_lines):
                    self._sched_activity = True

            holder = run_lock_holder()
            busy_other = holder is not None and holder != os.getpid()
            recent = (_time.time() - self._sched_last_line) < SCHEDULED_QUIET_SECONDS
            if busy_other or (self._sched_activity and recent):
                if not self._sched_busy:
                    self._sched_busy = True
                    self._sched_activity = True
                    self.progress_label_var.set("Scheduled run in progress\u2026")
                    self.progress_bar.configure(mode="indeterminate")
                    self.progress_bar.start(15)
            elif self._sched_activity:
                self._sched_activity = False
                if self._sched_busy:
                    self._sched_busy = False
                    self.progress_bar.stop()
                    self.progress_bar.configure(mode="determinate", value=0)
                self.progress_label_var.set(
                    f"Scheduled run finished ({datetime.now():%H:%M}) \u2014 refreshing Results and "
                    f"Visualization\u2026"
                )
                self._refresh_after_scheduled_run()
        except Exception as e:  # never let the watcher stop the window
            self.log(f"(scheduled-run watcher: {e})")
        self.after(SCHEDULED_POLL_MS, self._poll_scheduled)

    def _refresh_after_scheduled_run(self):
        """Read-only rescan with the SAVED settings (the ones the scheduled run
        used): no emails, no deletions, no history change, no lock. Only
        fills the Results and Visualization tabs."""
        if self._sched_refreshing:
            return
        self._sched_refreshing = True
        cfg = load_config()
        cfg["dry_run_sends_email"] = False
        cfg["dry_run_admin_email"] = False
        cfg["queue_emails_instead_of_sending"] = False

        def worker():
            try:
                run_data = run_cleanup(cfg, log=lambda *_: None, results_log=lambda *_: None,
                                       dry_run=True, label_as_test=True, auto_export=False)
            except Exception as e:
                self.after(0, self.progress_label_var.set, f"Scheduled run finished — refresh failed: {e}")
                self.after(0, setattr, self, "_sched_refreshing", False)
                return

            def apply():
                self._sched_refreshing = False
                self._last_viz_meta = {"system_name": run_data.get("system_name", ""),
                                       "max_age_days": run_data.get("max_age_days"),
                                       "retention_rule": run_data.get("retention_rule")}
                self._render_visualization(run_data["status_trees"], run_data.get("owner_status_trees", {}))
                self._render_results(run_data)
                self.progress_label_var.set(
                    f"Scheduled run finished ({datetime.now():%H:%M}) \u2014 Results and Visualization updated."
                )
            self.after(0, apply)

        threading.Thread(target=worker, daemon=True).start()

    def _update_progress(self, current, total, name):
        self.progress_bar.configure(maximum=max(total, 1), value=current)
        if total:
            self.progress_label_var.set(f"Processing {current} / {total}: {name}")
        else:
            self.progress_label_var.set("")

    def _progress_done(self):
        total = int(self.progress_bar.cget("maximum"))
        if total > 1 or self.progress_bar.cget("value"):
            self.progress_label_var.set(f"Done — processed {total} folder(s)/entit{'y' if total == 1 else 'ies'}.")
        self._refresh_queue_status()


# --------------------------------------------------------------------------
# Entry point
# --------------------------------------------------------------------------

def _make_console_output_safe():
    """On Windows, console/redirected output often uses a legacy code page
    (cp1252) that can't encode characters like ≥ or ✔ — printing one
    would abort a scheduled run. Switch stdout/stderr to UTF-8 and replace
    anything still unencodable instead of raising."""
    for stream in (sys.stdout, sys.stderr):
        if stream is None:  # pythonw.exe: no console at all
            continue
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, ValueError, OSError):
            pass


def main():
    _make_console_output_safe()
    if "--background" in sys.argv:
        run_background(load_config())
        return
    if "--run" in sys.argv:
        # Started by the Task Scheduler / launchd / systemd: there is usually no
        # console, so every line also goes, as it happens, to Logs/run_now.log
        # next to the tool (overwritten each run) — readable while it runs.
        live = None
        try:
            logs_dir = _tool_dir() / "Logs"
            logs_dir.mkdir(exist_ok=True)
            live = open(logs_dir / "run_now.log", "w", encoding="utf-8", buffering=1)
        except OSError:
            live = None

        def log_line(*parts):
            text = " ".join(str(x) for x in parts)
            try:
                print(text, flush=True)
            except Exception:
                pass
            if live:
                try:
                    for ln in text.splitlines() or [""]:
                        live.write(f"{datetime.now():%H:%M:%S}  {ln}\n")
                except Exception:
                    pass
        try:
            log_line(f"--run started ({sys.executable}, user {getpass.getuser()}, "
                     f"settings {CONFIG_PATH})")
            cfg = load_config()
            if cfg.get("paused", False):
                log_line("Tool is paused (see GUI > Automatic scheduling). Skipping this run.")
                return
            run_cfg, dry = resolve_scheduled_run(cfg)
            run_cleanup(run_cfg, log=log_line, dry_run=dry, label_as_test=False)
            log_line("--run finished.")
        except Exception:
            import traceback
            log_line("--run FAILED:\n" + traceback.format_exc())
            raise
        finally:
            if live:
                live.close()
        return
    if "--test-email" in sys.argv:
        try:
            send_test_email(load_config())
            print("Test email sent successfully.")
        except Exception as e:
            print(f"Test email FAILED: {e}")
            sys.exit(1)
        return
    if "--test-project-emails" in sys.argv:
        sent, failed = send_test_emails_to_owners(load_config(), log=print)
        if failed:
            sys.exit(1)
        return
    if "--send-mail-queue" in sys.argv:
        sent, failed = send_mail_queue(load_config(), log=print)
        if failed:
            sys.exit(1)
        return
    if "--export-mail-queue" in sys.argv:
        idx = sys.argv.index("--export-mail-queue")
        if idx + 1 >= len(sys.argv):
            print("Usage: --export-mail-queue <path>")
            sys.exit(1)
        n = export_mail_queue(sys.argv[idx + 1])
        print(f"Exported {n} queued message(s) to {sys.argv[idx + 1]}")
        return
    if "--import-mail-queue" in sys.argv:
        idx = sys.argv.index("--import-mail-queue")
        if idx + 1 >= len(sys.argv):
            print("Usage: --import-mail-queue <path>")
            sys.exit(1)
        n = import_mail_queue(sys.argv[idx + 1])
        print(f"Imported {n} message(s) into the local queue.")
        return
    app = CleanupApp()
    app.mainloop()


if __name__ == "__main__":
    main()
