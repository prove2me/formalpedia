-- Prove2me | Theorems.hex_af.hex_af.Thm_ChachaPolyCt_drvOk_of_families_v2
-- name    : ChachaPolyCt.drvOk_of_families_v2
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-13T20:07:53.950577+00:00
-- url     : https://prove2.me/theorems/afaf9f1a-3af3-594b-b692-bf5aedee4af3
-- title:
--   script.c, main's loop — each script token runs in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and all representations `HInv`, `EInv`, `CInv` of the allocator, the error queue and the AEAD contexts that meet `HeapOk`, `ErrOk`, `OsslOk` and `CtxOk` over `kernelProgram k`, `DrvOk_v2 (kernelProgram k) HInv EInv CInv` holds: one token of the driver's loop is a constant-time run (`CtRun`) from the loop head `0x1001758`.
--
--   From a loop-head state where the driver's data are public (`TokPre_v2`: the slot table, `argv`, the live blocks, the error queue, credits for the token's requests, standard input's position at most its length), the only secrets are the context objects, the stack below `sp` and the caller-saved registers (`drvSec`), and the machine represents an interpreter state of the script language whose verdict for this token is the public `v`. From there, every run reaches the next loop head, `main`'s epilogue or the end of the process (`TokStop`); two such runs have constant-time equivalent traces and stop in states that agree outside `drvSecOut`. While the process runs, memory changes only in the driver's footprint, `PSTATE.DIT` is kept, the context table's capacity stays or doubles as its growth request says, credits are conserved up to the blocks kept, and standard input's position stays at most its length; at the next loop head the index is `i + 1` and every represented interpreter state steps on the token (`tokStep`) to one the stop state represents (`TokPost_v2`). The bundle notes `ChachaPolyCt_Driver` and `ChachaPolyCt_Driver_v2` give the details.
--
--   It replaces `drvOk_of_families`, whose precondition admitted a standard-input position past the end of standard input, from which a token with zero-length reads cannot meet `TokPost`.
-- source:
--   the mission's driver, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's loop: one script token

import Definitions.hex_44.hex_d8.Def_ChachaPolyCt_Driver_v2

open ChachaPolyCt

theorem ChachaPolyCt.drvOk_of_families_v2 :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        DrvOk_v2 (kernelProgram k) HInv EInv CInv := by
  sorry
