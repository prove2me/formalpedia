-- Prove2me | Theorems.hex_98.hex_41.Thm_GroundTheory_Automorphic_CuspidalSpectrum_kbar_mul_zInf
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.kbar_mul_zInf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:49:49.073581+00:00
-- url     : https://prove2.me/theorems/9841c396-2743-5eae-b559-176bfc79a199
-- title:
--   Cuspidal Spectrum: kbar mul z Inf
-- statement:
--   The Cuspidal Spectrum construction uses the kbar mul z Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L226-L230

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.kbar_mul_zInf (κ : archGroup K n → ℂ) (a : archGroup K n) (t : {r : ℝ // 0 < r}) :
    kbar κ (a * zInf K n t) = kbar κ a := by sorry
