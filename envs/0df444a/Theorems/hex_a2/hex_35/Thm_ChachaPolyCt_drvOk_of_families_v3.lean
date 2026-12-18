-- Prove2me | Theorems.hex_a2.hex_35.Thm_ChachaPolyCt_drvOk_of_families_v3
-- name    : ChachaPolyCt.drvOk_of_families_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:24:02.421467+00:00
-- url     : https://prove2.me/theorems/a2350266-fb32-5d5f-a2cf-399e3ac03967
-- title:
--   script.c, main's loop — each script token runs in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and all representations `HInv`, `EInv`, `CInv` of the allocator, the error queue and the AEAD contexts that meet `HeapOk_v2`, `ErrOk`, `OsslOk` and `CtxOk` over `kernelProgram k`, `DrvOk_v2 (kernelProgram k) HInv EInv CInv` holds: one token of the driver's loop is a constant-time run (`CtRun`) from the loop head `0x1001758`.
--
--   From a loop-head state where the driver's data are public (`TokPre_v2`: the slot table, `argv`, the live blocks, the error queue, credits for the token's requests, standard input's position at most its length), the only secrets are the context objects, the stack below `sp` and the caller-saved registers (`drvSec`), and the machine represents an interpreter state of the script language whose verdict for this token is the public `v`. From there, every run reaches the next loop head, `main`'s epilogue or the end of the process (`TokStop`); two such runs have constant-time equivalent traces and stop in states that agree outside `drvSecOut`. While the process runs, memory changes only in the driver's footprint, `PSTATE.DIT` is kept, the context table's capacity stays or doubles as its growth request says, credits are conserved up to the blocks kept, and standard input's position stays at most its length; at the next loop head the index is `i + 1` and every represented interpreter state steps on the token (`tokStep`) to one the stop state represents (`TokPost_v2`). The bundle notes `ChachaPolyCt_Driver` and `ChachaPolyCt_Driver_v2` give the details.
--
--   It replaces `ChachaPolyCt.drvOk_of_families_v2` (afaf9f1a). The allocator contract that statement assumes (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   the mission's driver, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's loop: one script token (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_44.hex_d8.Def_ChachaPolyCt_Driver_v2

open ChachaPolyCt

theorem ChachaPolyCt.drvOk_of_families_v3 :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        DrvOk_v2 (kernelProgram k) HInv EInv CInv := by
  sorry
