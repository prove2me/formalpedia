-- Prove2me | Theorems.hex_bc.hex_51.Thm_ChachaPolyCt_startOk_and_exitOk
-- name    : ChachaPolyCt.startOk_and_exitOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:31:47.516902+00:00
-- url     : https://prove2.me/theorems/bc5163e4-d375-5449-9d8e-ed80f43bef88
-- title:
--   musl start and exit — _start reaches main with the C library initialised, and exit ends the process with its status
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `StartOk (kernelProgram k) ∧ ExitOk (kernelProgram k)` (bundle `ChachaPolyCt_Sys`).
--   - `StartOk`: from the loaded image of any input meeting the goal's precondition `ctPre` (`StartPre`, with public view `p`), every run reaches the entry of `main` or ends, and two runs from inputs with the same public view (they differ only in the contents of standard input) have constant-time equivalent traces and agree everywhere at the stop. At `main` (`MainEntry`): return address in `libc_start_main_stage2`, the allocator's, error queue's and exit path's start states, the weak-hook words and the driver's globals zero, `argc` in `x0` and `argv` in `x1` as C strings below $2^{48}$, an allocator environment owning the driver's globals, stack, `argv`, the error queue's statics and the exit path's data, pairwise disjoint (`MainLayout`), standard input unread and standard output writable, nothing written, the physical budget unchanged, the mappings within the goal's start bounds, and 1 MiB of writable stack, apart from the GOT and the thread descriptor, below a 16-byte aligned `sp` at most $2^{48}$.
--   - `ExitOk`: `exit(code)`, from a state where the exit path's data are as `ExitView` describes and public, `w0` public and 1 KiB of writable stack apart from the GOT and the thread descriptor: the process ends with status `code` (sign-extended from 32 bits), and two runs have constant-time equivalent traces.
--
--   The inputs are the ones upstream's `ProcessInputs.Valid` admits (through `ctPre`): among them, non-secure execution and a stack limit between 8 and 128 MiB.
--
--   `exit` is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call it.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), crt/crt1.c, src/env/__libc_start_main.c, src/exit/exit.c, src/exit/_Exit.c

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys

open ChachaPolyCt

theorem ChachaPolyCt.startOk_and_exitOk :
    ∀ k, KernelOk k → StartOk (kernelProgram k) ∧ ExitOk (kernelProgram k) := by
  sorry
