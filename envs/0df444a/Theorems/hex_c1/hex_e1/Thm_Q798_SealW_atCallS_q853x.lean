-- Prove2me | Theorems.hex_c1.hex_e1.Thm_Q798_SealW_atCallS_q853x
-- name    : Q798.SealW.atCallS_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:14:41.423745+00:00
-- url     : https://prove2.me/theorems/c1e1a194-7386-55ca-b5fc-4a53bd3eb5b4
-- title:
--   Q798.SealW.atCallS_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.SealW`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx Q798.Sealv`):
--
--   ```lean
--   theorem atCallS_q853x (hk : KernelOk k) (hH : HeapOk_v2 (kernelProgram k) HInv)
--       (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
--       (hM : MemOk (kernelProgram k))
--       (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X U : Bool → State}
--       (hX : GS p s B X) (hle : p.inp.2 ≤ p.out.2) (ug : Good U)
--       (uM : ∀ b, (U b).mem = callMemS (X b).mem p B) (uS : ∀ b, (U b).sp = B)
--       (uos : ∀ b, (U b).os = (X b).os) (utp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
--       (uv : ∀ b, (U b).vregs = (X b).vregs) (uf : ∀ b, (U b).fpsr = (X b).fpsr)
--       (ue : ∀ b, (U b).exclFails = (X b).exclFails)
--       (uR : ∀ b (i : BitVec 5), 11 ≤ i.toNat → i ≠ 30#5 → (U b).regs.read i = (X b).regs.read i)
--       (ua : ∀ b, (U b).regs.read 0#5 = p.q ∧ (U b).regs.read 1#5 = B + BitVec.ofNat 64 40 ∧
--         (U b).regs.read 2#5 = 1#64 ∧ (U b).regs.read 3#5 = p.out.1 + len64 p.inp.2 ∧
--         (U b).regs.read 4#5 = p.cell ∧ (U b).regs.read 5#5 = len64 (p.out.2 - p.inp.2) ∧
--         (U b).regs.read 6#5 = p.nonce.1 ∧ (U b).regs.read 7#5 = len64 p.nonce.2)
--       (u30 : ∀ b, (U b).regs.read 30#5 = 0x1005490#64) (upc : ∀ b, (U b).pc = ctxSealvAddr) :
--       Reach k s U (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s)
--   ```
--
--   **Definitions.** The statement is written with `Q789.Good`, `Q789.Reach`, `Q798.SealW.GS`, `Q798.SealW.WFinQ`, `Q798.SealW.WHyp` and `Q798.SealW.callMemS` (definitions bundle `Q853X000` of this split).
--
--   **Used by.** The proof of `Q798.SealW.callS_q853x` of this split imports it.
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

set_option maxHeartbeats 8000000 in
theorem atCallS_q853x (hk : KernelOk k) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X U : Bool → State}
    (hX : GS p s B X) (hle : p.inp.2 ≤ p.out.2) (ug : Good U)
    (uM : ∀ b, (U b).mem = callMemS (X b).mem p B) (uS : ∀ b, (U b).sp = B)
    (uos : ∀ b, (U b).os = (X b).os) (utp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
    (uv : ∀ b, (U b).vregs = (X b).vregs) (uf : ∀ b, (U b).fpsr = (X b).fpsr)
    (ue : ∀ b, (U b).exclFails = (X b).exclFails)
    (uR : ∀ b (i : BitVec 5), 11 ≤ i.toNat → i ≠ 30#5 → (U b).regs.read i = (X b).regs.read i)
    (ua : ∀ b, (U b).regs.read 0#5 = p.q ∧ (U b).regs.read 1#5 = B + BitVec.ofNat 64 40 ∧
      (U b).regs.read 2#5 = 1#64 ∧ (U b).regs.read 3#5 = p.out.1 + len64 p.inp.2 ∧
      (U b).regs.read 4#5 = p.cell ∧ (U b).regs.read 5#5 = len64 (p.out.2 - p.inp.2) ∧
      (U b).regs.read 6#5 = p.nonce.1 ∧ (U b).regs.read 7#5 = len64 p.nonce.2)
    (u30 : ∀ b, (U b).regs.read 30#5 = 0x1005490#64) (upc : ∀ b, (U b).pc = ctxSealvAddr) :
    Reach k s U (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  sorry

end

end Q798.SealW
end
