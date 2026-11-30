-- Prove2me | Theorems.hex_c2.hex_75.Thm_GlobalTheory_Amp_Model_sw_mulVec
-- name    : GlobalTheory.Amp.Model.sw_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:40:02.789649+00:00
-- url     : https://prove2.me/theorems/c2756de5-d1ef-4e87-95db-626e1e324eff
-- title:
--   Model: sw mul Vec
-- statement:
--   The Model construction uses the sw mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L75-L77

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

theorem GlobalTheory.Amp.Model.sw_mulVec (v : Fin (2 * 1 + 2 + 1) → ℂ) : sw *ᵥ v =
    (![v (4 : Fin 5), v (1 : Fin 5), v (2 : Fin 5), v (3 : Fin 5), v (0 : Fin 5)] : Fin 5 → ℂ) := by sorry
