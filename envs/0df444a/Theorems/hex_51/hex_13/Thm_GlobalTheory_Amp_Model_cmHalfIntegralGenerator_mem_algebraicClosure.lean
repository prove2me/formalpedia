-- Prove2me | Theorems.hex_51.hex_13.Thm_GlobalTheory_Amp_Model_cmHalfIntegralGenerator_mem_algebraicClosure
-- name    : GlobalTheory.Amp.Model.cmHalfIntegralGenerator_mem_algebraicClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:16:04.466774+00:00
-- url     : https://prove2.me/theorems/51139c7d-53fa-5f97-8298-bb3dfcd99e58
-- title:
--   Model: cm Half Integral Generator mem algebraic Closure
-- statement:
--   The Model construction uses the cm Half Integral Generator mem algebraic Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L113-L125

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

theorem GlobalTheory.Amp.Model.cmHalfIntegralGenerator_mem_algebraicClosure : (WithLp.toLp 2 (![0, -1, 0, 0, 0] : Fin 5 → ℂ) : EuclideanSpace ℂ (Fin (2 * 1 + 2 + 1))) ∈
    Ppos 2 1 z0 z1 sw xx := by sorry
