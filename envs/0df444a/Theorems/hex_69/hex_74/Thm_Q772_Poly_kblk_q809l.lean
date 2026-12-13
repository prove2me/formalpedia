-- Prove2me | Theorems.hex_69.hex_74.Thm_Q772_Poly_kblk_q809l
-- name    : Q772.Poly.kblk_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:57.084516+00:00
-- url     : https://prove2.me/theorems/6974c7db-91a6-5b8b-8cd6-18437f0c0650
-- title:
--   Q772.Poly.kblk_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem kblk_q809l {E : Bool → State} (hR : Run E s₀) :
--       ∀ (is : List Instr), is.all isPure = true → ∀ (o : Nat) (V : Bool → Vw)
--         (pc pc' : BitVec 64),
--       (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some →
--       (∀ b, Code (V b).m) →
--       (∀ n, n < is.length → ∀ b, pc + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30) →
--       pc = BitVec.ofNat 64 (0x1001000 + o) → o + 4 * is.length ≤ 0xe000 ∧ (o + 4 * is.length ≤ 0x704 ∨ 0x197c ≤ o) → o % 4 = 0 →
--       pc' = pc + BitVec.ofNat 64 (4 * is.length) →
--       Reach k s₀ (fun b => mk (E b) (blk is (V b)) pc') Q →
--       Reach k s₀ (fun b => mk (E b) (V b) pc) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Code`, `Q772.Reach`, `Q772.word`, `Q772.Poly.Run`, `Q772.Poly.Vw`, `Q772.Poly.blk`, `Q772.Poly.isPure` and `Q772.Poly.mk` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l` and `Q772.Poly.mulSeg_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kblk_q809l {E : Bool → State} (hR : Run E s₀) :
    ∀ (is : List Instr), is.all isPure = true → ∀ (o : Nat) (V : Bool → Vw)
      (pc pc' : BitVec 64),
    (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some →
    (∀ b, Code (V b).m) →
    (∀ n, n < is.length → ∀ b, pc + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30) →
    pc = BitVec.ofNat 64 (0x1001000 + o) → o + 4 * is.length ≤ 0xe000 ∧ (o + 4 * is.length ≤ 0x704 ∨ 0x197c ≤ o) → o % 4 = 0 →
    pc' = pc + BitVec.ofNat 64 (4 * is.length) →
    Reach k s₀ (fun b => mk (E b) (blk is (V b)) pc') Q →
    Reach k s₀ (fun b => mk (E b) (V b) pc) Q := by
  sorry

end Q772.Poly
end
