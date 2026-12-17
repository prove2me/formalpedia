-- Prove2me | Theorems.hex_bb.hex_58.Thm_ChachaPolyCt_startOk_and_exitOk_v2
-- name    : ChachaPolyCt.startOk_and_exitOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:23:58.50276+00:00
-- url     : https://prove2.me/theorems/bb588be8-27d9-5ace-b961-3b6a3b616f7f
-- title:
--   musl start and exit — _start reaches main with the C library initialised, and exit ends the process with its status
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `StartOk_v2 (kernelProgram k) ∧ ExitOk (kernelProgram k)` (bundle `ChachaPolyCt_Sys`).
--   - `StartOk_v2`: from the loaded image of any input meeting the goal's precondition `ctPre` (`StartPre`, with public view `p`), every run reaches the entry of `main` or ends, and two runs from inputs with the same public view (they differ only in the contents of standard input) have constant-time equivalent traces and agree everywhere at the stop. At `main` (`MainEntry_v2`): return address in `libc_start_main_stage2`, the allocator's, error queue's and exit path's start states, the weak-hook words and the driver's globals zero, `argc` in `x0` and `argv` in `x1` as C strings below $2^{48}$, an allocator environment owning the driver's globals, stack, `argv`, the error queue's statics and the exit path's data, pairwise disjoint (`MainLayout_v2`), standard input unread and standard output writable, nothing written, the physical budget unchanged, the mappings within the goal's start bounds, and 1 MiB of writable stack, apart from the GOT and the thread descriptor, below a 16-byte aligned `sp` at most $2^{48}$.
--   - `ExitOk`: `exit(code)`, from a state where the exit path's data are as `ExitView` describes and public, `w0` public and 1 KiB of writable stack apart from the GOT and the thread descriptor: the process ends with status `code` (sign-extended from 32 bits), and two runs have constant-time equivalent traces.
--
--   The inputs are the ones upstream's `ProcessInputs.Valid` admits (through `ctPre`): among them, non-secure execution and a stack limit between 8 and 128 MiB.
--
--   `exit` is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call it.
--
--   It replaces `ChachaPolyCt.startOk_and_exitOk` (bc5163e4). The allocator contract that statement states (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image; `MainEntry_v2` asks for it at `main`'s entry.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), crt/crt1.c, src/env/__libc_start_main.c, src/exit/exit.c, src/exit/_Exit.c (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2

open ChachaPolyCt

theorem ChachaPolyCt.startOk_and_exitOk_v2 :
    ∀ k, KernelOk k → StartOk_v2 (kernelProgram k) ∧ ExitOk (kernelProgram k) := by
  sorry
