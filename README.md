# PoL CleanUp

Age-based data cleanup with email notifications for the PoL Microscopy facility (TU Dresden).
Data older than a set number of days is deleted, but only after users have been warned by email.

One file, no install beyond Python itself:
- [file_cleanup_gui.py](https://gitlab.mn.tu-dresden.de/pol-microscopy-image-analysis/cleanup-data-solution/-/raw/main/file_cleanup_gui.py?ref_type=heads&inline=false) contains the GUI, scheduling, and headless/CLI entry points, all in one script.
- `PoL_CleanUp_Help.html` (optional, next to the script) is the user guide opened by **Help → Read guide**.

---

## How it works

- **Watched folders:** you list the "General folders" to watch (e.g. whole drives such as `D:\`, `E:\`). Every folder named `PROJECTS` inside them is detected automatically, at any depth and in any capitalization. There is no separate list to maintain. System folders (recycle bin, `System Volume Information`, `.Trashes`, …) are always skipped.
- **Inside a PROJECTS folder, each subfolder is handled separately:**
  - **Named like an email address** (e.g. `anna.muster@tu-dresden.de`): that person gets their own notification emails. The same address under several PROJECTS folders counts as one person.
  - **Any other name ("unassigned"):** reported to the admin only. Tick *Ignore non-email subfolders* to leave these completely untouched.
  - **Excluded folders** (General tab): folder names (e.g. `pol_microscopy@tu-dresden.de`) or full paths that are never deleted and never emailed about; the admin sees them in magenta in the Visualization tab and in the run summary.
- **Deletion scope:** by default, only data inside PROJECTS folders is ever deleted. Everything else is scanned and reported only. Deleting outside PROJECTS is a separate option, confirmed with a warning when you enable it and again before every run.
- **Age:** a file's age is its **last-modified** date (not the creation or last-opened date). Editing or re-saving a file restarts its countdown.

### Two modes (General tab)

| | Acquisition PC | Processing PC |
|---|---|---|
| **What is tracked** | Every file on its own, inside `PROJECTS/<email>/` | Every `PROJECT<number>` folder inside `PROJECTS/<email>/` as **one unit** (`PROJECT0`, `PROJECT12`, `project3`, … — any capitalization, optionally with a name after an underscore: `PROJECT4_Zebrafish`) |
| **Deleted when** | The file is older than the deletion age (default **42 days**) | The later of **90 days** after the folder was created and **42 days** after the last change to anything inside it; then the whole folder is deleted |
| **Default warnings** | 14, 7, 3, 1 days before deletion | 21, 14, 7, 3, 1 days before deletion |
| **Anything else in the user folder** | Handled like all other files | Reported to the user and the admin as a **file issue** (at most once a week) and **never deleted** |

### Safety rules

- **Nothing is deleted without a prior email.** Each warning step is sent once, and every email quotes the real deletion date.
- **Minimum notice (default on, 14 days):** nothing is deleted sooner than 14 days after the first warning. Data that is already old when first seen (e.g. an existing backlog) gets its first warning right away and is deleted 14 days later at the earliest. Steps it has already passed are skipped, not sent in a row. With minimum notice switched off, such data gets a one-time **final notice** instead and is deleted on the next run.
- **A warning that couldn't be sent doesn't count** — it goes out again on the next run.
- **Small files** (below 50 KB by default, e.g. `.DS_Store`) are deleted on the same schedule but left out of emails. A user whose only due files are that small gets no email.
- **Empty folders** left after deletion are removed — never a watched folder, a PROJECTS folder, or a user folder itself.

### Example: Acquisition PC, default settings, daily runs

| File age | What happens |
|---|---|
| 28 days | 1st warning: "due for deletion on ⟨date⟩" |
| 35 days | Reminder (7 days left) |
| 39, 41 days | Reminders (3 days, 1 day left) |
| 42 days | Deleted; the user gets a "deleted" email |

---

## Emails

### To users

- **Warnings / final notice:** one combined table of the user's data with a coloured bar per folder, the deletion date with a countdown (e.g. "30 Nov 2026 (in 27 days)"), and the 5 biggest due files of each folder. Long names are shortened in the email.
  - Colours: **green** = not scheduled for deletion · **orange** = upcoming (from the first warning on) · **red** = due (< 1 week).
  - Attached: the **full list** of every due and upcoming file with its deletion date (a small HTML page that opens in any browser).
- **Deleted:** users get an email that their data has been deleted (Acquisition PC: "Done — N file(s) deleted"; Processing PC: "N PROJECT folder(s) deleted"). The attached full list shows the files that are still due first and, at the end, every file deleted in that run.
- **Failed deletions** are reported to the admin only; users are not emailed about them.
- **File issues (Processing PC):** items outside a PROJECT folder, with the request to move them into one.
- **Subjects:** real emails start with `PoL Data Storage - <system name>:`. Tests use `[Data Storage TEST - <system name>]`.

### To the admin

- **Run summary:** status tiles (deleted, could not delete, final notices, upcoming), alerts (unreachable drives, failed deletions), the per-folder table, and the **PROJECTS details** (who was emailed with what, per-user figures and folder tables) — all in one email.
- **How often** (Email tab → *Send it*):
  - **only when something happened** (default): a user was emailed, data was deleted, or there was a problem;
  - **after every run**;
  - **once a week** on a chosen weekday, with a list of everything since the previous summary; problems are still emailed right away.
- **Scheduled runs enabled / disabled / paused / resumed:** a short notice with computer, user, system name and schedule.
- **Test buttons:** *Send Test Email* checks SMTP; *Test All Owner Emails* sends every user a test (with the real table and attachment) and the admin an overview.
- **Tip for many PCs:** all admin emails come from the same sender address, so one mail rule can sort them into their own folder (keep subjects containing "problem" in the inbox).

### Delivery

- **No SMTP access on this machine:** emails (including attachments) can be queued, exported, and sent from another computer.
- **SMTP password storage:** with the optional `keyring` package and a working OS credential store (Windows Credential Locker, macOS Keychain, Linux Secret Service), the password is kept there instead of in the settings file. Otherwise it falls back to the settings file, locked to owner-only (`0600`). A label next to the password field shows which mode is active.

---

## Setting up on a fresh computer

### Requirements
Only Python 3 with `tkinter`; everything else is standard library.

Optional:
```bash
pip install keyring           # SMTP password in the OS keychain instead of a file
pip install pystray pillow    # tray icon for the Windows background service
```

### Windows
1. Install Python 3 (python.org or Miniconda), with "Add to PATH" ticked.
2. Copy `file_cleanup_gui.py` (and `PoL_CleanUp_Help.html`) into one folder and run `python file_cleanup_gui.py`.
3. Configure everything, click **Save Settings**, then set up scheduling on **Scheduling → Windows**.

### Linux
1. Install Python and Tk, e.g. `sudo apt install python3 python3-tk`.
2. Copy the script anywhere and run `python3 file_cleanup_gui.py`.
3. Configure, **Save Settings**, then enable the timer on **Scheduling → Linux**.

### macOS
1. Python 3 with Tkinter (python.org installer, or Homebrew `python-tk`).
2. Copy the script anywhere and run `python3 file_cleanup_gui.py`.
3. Configure, **Save Settings**, then enable the job on **Scheduling → macOS**.
4. If watched folders are in Desktop / Documents / cloud storage / external or network volumes, grant the Python interpreter **Full Disk Access** (System Settings → Privacy & Security). The `?` button on the macOS tab shows the exact interpreter path.

### Starting on drives that already hold old data

- **Initial Cleanup…** (Scheduling tab): a one-time run that deletes everything past the retention period in the email-named user folders **right away, without warnings**. A preview runs first; then the button turns into a red **DELETE** button, so you can check the Results and Visualization tabs. Clicking it asks you to type `DELETE`; **Cancel** drops it at any point. Users get one email that their data has been deleted. Unassigned folders and everything outside PROJECTS are not touched. Afterwards the normal schedule applies.
- **Alternative without the initial cleanup:** just start the scheduled runs — old data gets its first warning and is deleted 14 days later (4 warnings per user with the defaults).

---

## Usage

```bash
python3 file_cleanup_gui.py            # settings window
python3 file_cleanup_gui.py --run      # one scan / notify / delete pass with the saved settings
```

| Other flags | |
|---|---|
| `--background` | Windows background service (normally auto-started at login) |
| `--test-email` | Send one SMTP test email to the admin |
| `--test-project-emails` | Send a test notification to every PROJECTS user |
| `--send-mail-queue` | Send queued emails |
| `--export-mail-queue <path>` / `--import-mail-queue <path>` | Move the mail queue between machines |

`--run` is what the macOS launchd job and the Linux systemd timer call. It is also what the Windows Task Scheduler should point at (see Scheduling below).

## Scheduling (Scheduling tab)

- **Frequency:** "Daily at HH:MM", or **every N minutes/hours** (for testing, minimum 5 min).
- **Warning schedule:** freely editable (e.g. 21, 14, 7, 3, 1). The first warning also sets the orange "upcoming" band in all emails and visualizations.
- **macOS:** a launchd job. The **Run background job now (test)** button starts it exactly as scheduled.
  - If the Mac is asleep at the scan time, the run happens on wake.
  - If it's off or you're logged out, that day is skipped.
- **Linux:** a `systemd --user` timer; a missed daily run is caught up after boot.
- **Windows:** a hidden background service registered at login. It checks once a minute and picks up saved changes without a restart. It only runs while a user is logged in (the screen may be locked); a missed daily run is caught up once after login. The status line on the Windows tab must say "background service running"; "NOT running" means no scheduled runs happen until the next login or Save Settings.
- **Windows without anyone logged in:** use the Windows Task Scheduler instead of the built-in service (step-by-step in `PoL_CleanUp_Windows_Task_Scheduler.pdf`). In short:
  - **General tab:** the same Windows account the tool was set up with; tick **Run whether user is logged on or not** and **Run with highest privileges**. Without admin rights, files created by other users usually can't be deleted ("Access is denied", `[WinError 5]`, in the log), even if the account is an administrator.
  - **Actions tab:** Program `…\python.exe`; arguments `"<tool folder>\file_cleanup_gui.py" --run`; Start in `<tool folder>` (or empty). Both paths must point to the same, existing folder; a wrong Start in gives "The directory name is invalid" (`0x8007010B`).
  - With Miniconda, if Python hangs when started directly, point the task at `run_cleanup.bat` instead.
  - Switch off the tool's own Windows scheduling, so runs don't happen twice. Each run writes `Logs/run_now.log`.
  - **Deleting from the window** (Run Now, Initial Cleanup): start the tool with **Run as administrator**, for the same reason.
- **Restarts:** a restart never causes duplicate emails. Each warning step is recorded per file, and lock files from before a restart are ignored.
- **Scheduled runs use the saved settings.** Click **Save Settings** after changes; an enabled job is updated automatically.
- **Scheduled runs are dry runs:** notify, but never delete. Useful for running the notification pipeline live before switching on deletion.
- **Pause / Resume Auto Runs** (bottom right) stops scheduled runs instantly. **Run Now** always works. Pause is always saved, whatever "Remember" says.
- **One run at a time:** a scheduled run and a manual Run Now never overlap.

## Testing

- **Preview (Dry Run):** never deletes and doesn't change the notification history. It can send no emails, the admin emails only, or admin and user emails (as `[Data Storage TEST]`), on every preview.
- **Reset Notification History** (Scheduling tab): forget what was sent, for everything or one user. A backup is kept.
- **Visualization tab:** browse users with ◀ ▶, including each user's data and notifications sent so far.
- **`?` buttons:** print explanations to the Log.

## Performance

- **Drives in parallel:** different drives or network shares are scanned at the same time.
- **Folders in parallel:** on one drive, up to *N* user folders are scanned at once (*N* = Parallel scan workers).
- **Worker guide:** 1–4 for local disks, 8–16 for network shares. The Log reports how long each scan took.

## Settings and files

- **"Remember tab settings":** each settings tab (General, Scheduling, Performance, Email) has one checkbox at the top right that decides whether that whole tab is written to the settings file. Untick one (e.g. Email, to keep the SMTP password off disk) and that tab resets to defaults on the next launch, and scheduled runs use those defaults too; the current session is unaffected.
- **Crash-safe writes:** every JSON file is written via a temp file and atomic rename. The notification history is saved after each folder, so a crash mid-run never corrupts it or loses work that was already processed.
- **Every run is recorded** in the `Logs` folder next to the script — scheduled runs and runs started from the window, including quiet runs where no email went out: the full run log (`summary_<date_time>.txt`) and the run summary page (`notification_admin_summary_<date_time>.html`), plus HTML copies of user notifications. The folder grows over time; clean it up now and then if needed.

| Path | Content |
|---|---|
| `~/.file_cleanup_config.json` | Settings (owner-only permissions) |
| `~/.file_cleanup_state.json` | Notification history (per file / per PROJECT folder) |
| `~/.file_cleanup_admin_pending.json` | Events collected for the weekly admin summary |
| `~/.file_cleanup_schedule_state.json` | Last scheduled run (Windows background service) |
| `~/.file_cleanup_mail_queue.json` | Queued emails |
| `~/.file_cleanup_launchd.log` / `~/.file_cleanup_systemd.log` / `~/.file_cleanup_background.log` | Scheduled-run output (macOS / Linux / Windows) |
| `Logs/` (next to the script) | Run logs, run summary pages and HTML copies of notifications |

---

## A known limitation

Deletion is based purely on each file's last-modified date. The tool cannot tell genuinely new data from old data with a refreshed timestamp:
- A copy that resets the date (e.g. `cp` without a preserve flag) restarts the countdown.
- A copy that keeps it (Finder/Explorer drag-and-drop usually does) does not.

This is inherent to any timestamp-based retention tool. A content-hash system would close the gap, but at real cost for large datasets, so it is left as a policy question.

---

## About

<p align="center">
  <img src="about_broom.svg" alt="A cheerful broom sweeping up dust" width="300">
</p>

<p align="center">
  <b>PoL CleanUp</b><br>
  Age-based folder cleanup with email notifications for the PoL Microscopy facility.
</p>

Conceived, tested and refined by Johannes Girstmair at PoL Microscopy, TU Dresden — written with Claude.ai (Anthropic).

**PoL Microscopy**<br>
Physics of Life (PoL), TU Dresden<br>
Arnoldstraße 18, 01307 Dresden<br>
[pol_microscopy@tu-dresden.de](mailto:pol_microscopy@tu-dresden.de) · [physics-of-life.tu-dresden.de/polmicro](https://physics-of-life.tu-dresden.de/polmicro)
