-- Prove2me | Theorems.hex_81.hex_db.Thm_GroundTheory_PAdicHodge_DMTeich_exists_fixed_of_lattice
-- name    : GroundTheory.PAdicHodge.DMTeich.exists_fixed_of_lattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:52:02.589869+00:00
-- url     : https://prove2.me/theorems/81dbd0f4-3c81-4ad7-90ae-2099fa9b772c
-- title:
--   DMTeich: exists fixed of lattice
-- statement:
--   The DMTeich construction uses the exists fixed of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L671-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L671-L685

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]

theorem GroundTheory.PAdicHodge.DMTeich.exists_fixed_of_lattice [IsAlgClosed L] (U : FixedUnif F) (e : ℕ) (he : 0 < e) (g : H →+ H)
    (hg : ∀ (a : T.B) (x : H), g (a • x) = (⇑F.toB)^[e] a • g x)
    {n : ℕ} (b : Fin n → H) (hb : LinearIndependent T.B b)
    (A : Matrix (Fin n) (Fin n) Γ)
    (hA : ∀ j, g (b j) = ∑ i, algebraMap Γ T.B (A i j) • b i)
    (x₀ : Fin n → Γ)
    (hx₀ : ∀ N, redV T ((⇑(matOp A ((F.φ : Γ →+* Γ) ^ e)))^[N] x₀) ≠ 0) :
    ∃ y : Fin n → Γ, redV T y ≠ 0 ∧ ofCoord T b y ≠ 0 ∧
      g (ofCoord T b y) = ofCoord T b y := by sorry
