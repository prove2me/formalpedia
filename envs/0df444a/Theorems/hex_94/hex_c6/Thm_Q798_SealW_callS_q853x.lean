-- Prove2me | Theorems.hex_94.hex_c6.Thm_Q798_SealW_callS_q853x
-- name    : Q798.SealW.callS_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:17:33.140426+00:00
-- url     : https://prove2.me/theorems/94c64388-a3bf-5bb0-a4df-1e5213ae085f
-- title:
--   Q798.SealW.callS_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.SealW`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx Q798.Sealv`):
--
--   ```lean
--   theorem callS_q853x (hk : KernelOk k) (hH : HeapOk_v2 (kernelProgram k) HInv)
--       (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
--       (hM : MemOk (kernelProgram k))
--       (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X : Bool → State}
--       (hX : GS p s B X) (hpc : ∀ b, (X b).pc = 0x1005458#64)
--       (h5 : ∀ b, (X b).regs.read 5#5 = len64 (p.out.2 - p.inp.2)) (hle : p.inp.2 ≤ p.out.2) :
--       Reach k s X (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s)
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q798.SealW.GS`, `Q798.SealW.WFinQ` and `Q798.SealW.WHyp` (definitions bundle `Q853X000` of this split).
--
--   **Used by.** The proof of `Q798.SealW.ctx_seal__q853x` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
theorem callS_q853x (hk : KernelOk k) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X : Bool → State}
    (hX : GS p s B X) (hpc : ∀ b, (X b).pc = 0x1005458#64)
    (h5 : ∀ b, (X b).regs.read 5#5 = len64 (p.out.2 - p.inp.2)) (hle : p.inp.2 ≤ p.out.2) :
    Reach k s X (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  sorry

end

end Q798.SealW
end
