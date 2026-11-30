-- Prove2me | Theorems.hex_86.hex_aa.Thm_GlobalTheory_Amp_Model_proj_eq
-- name    : GlobalTheory.Amp.Model.proj_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:16:07.29184+00:00
-- url     : https://prove2.me/theorems/86aac282-0d08-5138-91ec-00f351a478f6
-- title:
--   Model: proj eq
-- statement:
--   The Model construction uses the proj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L152-L157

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

theorem GlobalTheory.Amp.Model.proj_eq : (Ppos 2 1 z0 z1 sw xx).starProjection (WithLp.toLp 2 (![-1/2, -1, 0, 0, 1] : Fin 5 → ℂ)) =
    WithLp.toLp 2 (![0, -1, 0, 0, 0] : Fin 5 → ℂ) := by sorry
