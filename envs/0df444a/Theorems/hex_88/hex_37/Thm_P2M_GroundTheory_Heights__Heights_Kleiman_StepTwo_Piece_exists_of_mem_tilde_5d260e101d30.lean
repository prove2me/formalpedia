-- Prove2me | Theorems.hex_88.hex_37.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_of_mem_tilde_5d260e101d30
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_of_mem_tilde_5d260e101d30
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:06.833865+00:00
-- url     : https://prove2.me/theorems/88375c2e-1573-5edc-94df-724949b45422
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists of mem tilde 5d260e101d30: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists of mem tilde 5d260e101d30
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists of mem tilde 5d260e101d30 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists of mem tilde 5d260e101d30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L145-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L145-L179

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
omit [IsScalarTower S Ω E]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_of_mem_tilde_5d260e101d30 (M : FinGradedSub (S := S) (x := x) E) (I : Chart x) {c : ℤ} {y : E}
    (hy : y ∈ M.tilde c I) : ∃ (t : Poly S N) (d : ℕ), t ∈ monos I.1 ∧ t.IsHomogeneous d ∧
      ∃ n ∈ M.piece (d + c), y = (aeval x t)⁻¹ • n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«exists_of_mem_tilde» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_of_mem_tilde_5d260e101d30
