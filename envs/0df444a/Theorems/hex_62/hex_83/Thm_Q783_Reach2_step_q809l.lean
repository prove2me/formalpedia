-- Prove2me | Theorems.hex_62.hex_83.Thm_Q783_Reach2_step_q809l
-- name    : Q783.Reach2.step_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:14.856041+00:00
-- url     : https://prove2.me/theorems/628322d1-7e0a-5f91-9b5b-0e658ae38c3d
-- title:
--   Q783.Reach2.step_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt Q772`):
--
--   ```lean
--   theorem Reach2.step_q809l (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
--       (f : Bool → State → State)
--       (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
--       (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
--       (hi : i ≠ .system false 0#16)
--       (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (hx : ∀ b, execInstPure i (S b) = f b (S b))
--       (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
--       (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat)
--       (h : Reach2 k s₀ (fun b => f b (S b)) Q) : Reach2 k s₀ S Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Clean`, `Q772.Good`, `Q772.word` and `Q783.Reach2` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q783.pro_ok_q809l` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {s₀ S T : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach2.step_q809l (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat)
    (h : Reach2 k s₀ (fun b => f b (S b)) Q) : Reach2 k s₀ S Q := by
  sorry

end Q783
end
