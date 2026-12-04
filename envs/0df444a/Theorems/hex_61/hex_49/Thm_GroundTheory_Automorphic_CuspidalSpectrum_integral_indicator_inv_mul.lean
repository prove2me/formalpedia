-- Prove2me | Theorems.hex_61.hex_49.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integral_indicator_inv_mul
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.integral_indicator_inv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:10.367573+00:00
-- url     : https://prove2.me/theorems/61490ed9-840d-59cf-a46a-f0979731235b
-- title:
--   Cuspidal Spectrum: integral indicator inv mul
-- statement:
--   The Cuspidal Spectrum construction uses the integral indicator inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L187-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L187-L221

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.integral_indicator_inv_mul (r : {r : ℝ // 0 < r}) :
    ∫ s, posRealUnitInterval.indicator (fun _ => (1 : ℂ)) (s⁻¹ * r) ∂posRealMeasure = 1 := by sorry
