-- Prove2me | Theorems.hex_9d.hex_24.Thm_GlobalTheory_AdeleScale_qV_ne_zero
-- name    : GlobalTheory.AdeleScale.qV_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:17.113465+00:00
-- url     : https://prove2.me/theorems/9d24bb4c-ddd0-5d68-9576-80ea0f7f0fba
-- title:
--   Adele Scale: q V ne zero
-- statement:
--   The Adele Scale construction uses the q V ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AddHaarMapMulFiniteIdeleOfUniformizerPowers.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AddHaarMapMulFiniteIdeleOfUniformizerPowers.lean#L15-L17

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_44.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddHaarMapMulFiniteIdeleOfUniformizerPowers
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
open scoped Pointwise
open GlobalTheory GlobalTheory.AdeleScale
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.AdeleScale.qV_ne_zero (v : HeightOneSpectrum (𝓞 E)) : (qV E v : ℝ) ≠ 0 := by sorry
