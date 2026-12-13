-- Prove2me | Theorems.hex_c7.hex_bd.Thm_ChachaPolyCt_drvOk_of_families
-- name    : ChachaPolyCt.drvOk_of_families
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-13T15:37:52.750284+00:00
-- url     : https://prove2.me/theorems/c7bd7765-cc9d-5ab6-9af0-615fedf03321
-- title:
--   script.c, main's loop — each script token runs in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and all representations `HInv`, `EInv`, `CInv` of the allocator, the error queue and the AEAD contexts that meet `HeapOk`, `ErrOk`, `OsslOk` and `CtxOk` over `kernelProgram k`, `DrvOk (kernelProgram k) HInv EInv CInv` holds: one token of the driver's loop is a constant-time run (`CtRun`) from the loop head `0x1001758`.
--
--   From a loop-head state where the driver's data are public (`TokPre`: the slot table, `argv`, the live blocks, the error queue, credits for the token's requests) and the only secrets are the context objects, the stack below `sp` and the caller-saved registers (`drvSec`), and where the machine represents an interpreter state of the script language whose verdict for this token is the public `v`, every run reaches the next loop head, `main`'s epilogue or the end of the process (`TokStop`); two such runs have constant-time equivalent traces and stop in states that agree outside `drvSecOut`. While the process runs, memory changes only in the driver's footprint, `PSTATE.DIT` is kept, the context table's capacity stays or doubles as its growth request says, and credits are conserved up to the blocks kept; at the next loop head the index is `i + 1` and every represented interpreter state steps on the token (`tokStep`) to one the stop state represents (`TokPost`). The bundle note `ChachaPolyCt_Driver` gives the details.
-- source:
--   the mission's driver, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's loop: one script token

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver

open ChachaPolyCt

theorem ChachaPolyCt.drvOk_of_families :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        DrvOk (kernelProgram k) HInv EInv CInv := by
  sorry
