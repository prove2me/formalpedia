-- Prove2me | Theorems.hex_c7.hex_0f.Thm_Q798_SealW_callS_q806x
-- name    : Q798.SealW.callS_q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:39.92619+00:00
-- url     : https://prove2.me/theorems/c70f98c7-e63b-5988-83cc-8cfe8614d4ed
-- title:
--   Q798.SealW.callS_q806x: intermediate lemma of Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.SealW`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx Q798.Sealv`):
--
--   ```lean
--   theorem callS_q806x (hk : KernelOk k) (hH : HeapOk (kernelProgram k) HInv)
--       (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
--       (hM : MemOk (kernelProgram k))
--       (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X : Bool → State}
--       (hX : GS p s B X) (hpc : ∀ b, (X b).pc = 0x1005458#64)
--       (h5 : ∀ b, (X b).regs.read 5#5 = len64 (p.out.2 - p.inp.2)) (hle : p.inp.2 ≤ p.out.2) :
--       Reach k s X (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s)
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q798.SealW.GS`, `Q798.SealW.WFinQ` and `Q798.SealW.WHyp` (definitions bundle `Q806X000` of this split).
--
--   **Used by.** The proof of `Q798.SealW.ctx_seal__q806x` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000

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
theorem callS_q806x (hk : KernelOk k) (hH : HeapOk (kernelProgram k) HInv)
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
