-- Prove2me | Theorems.hex_63.hex_d2.Thm_GlobalTheory_Amp_Model_ball_pos_fin
-- name    : GlobalTheory.Amp.Model.ball_pos_fin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:17:27.707019+00:00
-- url     : https://prove2.me/theorems/63d21d8b-daba-50a3-bc8f-f0d3c5812efd
-- title:
--   Model: ball pos fin
-- statement:
--   The Model construction uses the ball pos fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L316-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L316-L318

import Mathlib
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Model

theorem GlobalTheory.Amp.Model.ball_pos_fin {m : ℕ} (S : Set (Matrix (Fin m) (Fin m) ℂ)) {ρ : ℝ} (h : 0 < ρ) :
    0 < volume (Metric.ball (0 : lieE S) ρ) ∧ volume (Metric.ball (0 : lieE S) ρ) < ⊤ := by sorry
