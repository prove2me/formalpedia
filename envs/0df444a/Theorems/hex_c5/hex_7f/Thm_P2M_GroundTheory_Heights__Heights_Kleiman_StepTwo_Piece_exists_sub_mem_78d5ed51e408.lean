-- Prove2me | Theorems.hex_c5.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_sub_mem_78d5ed51e408
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_sub_mem_78d5ed51e408
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:12.403733+00:00
-- url     : https://prove2.me/theorems/c57f6bf1-4f76-5d21-b8f4-6447a10726cf
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists sub mem 78d5ed51e408: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists sub mem 78d5ed51e408
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists sub mem 78d5ed51e408 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists sub mem 78d5ed51e408 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L290-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L290-L338

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} (pp : Ideal (Poly S N)) (Q : SubSystem S x Ω)
  (c : ℤ)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_sub_mem_78d5ed51e408
    (hN : ∀ c, N₁.piece c = N₀.piece c ⊔ Submodule.span S
      {z | ∃ (f : Poly S N) (d : ℕ), f.IsHomogeneous d ∧ e + d = c ∧ z = aeval x f • g})
    (I : Chart x) {y : E} (hy : y ∈ ((N₁.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I) :
    y ∈ approx I ((Q.twist (twistSys S x (c - e))).sub I)
      (((N₀.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«exists_sub_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_sub_mem_78d5ed51e408
