-- Prove2me | Theorems.hex_9b.hex_2a.Thm_GlobalTheory_Amp_Model_vec_eq
-- name    : GlobalTheory.Amp.Model.vec_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:17:01.699786+00:00
-- url     : https://prove2.me/theorems/9b2a1824-1bba-586c-8f29-ca754f88aa4d
-- title:
--   Model: vec eq
-- statement:
--   The Model construction uses the vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L109-L111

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

theorem GlobalTheory.Amp.Model.vec_eq : xx⁻¹ *ᵥ (sw⁻¹ *ᵥ bvec (eI 2 1 0)) = (![-1/2, -1, 0, 0, 1] : Fin 5 → ℂ) := by sorry
