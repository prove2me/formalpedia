-- Prove2me | Theorems.hex_90.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_finAvgFun_sub_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_finAvgFun_sub_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:54:08.020607+00:00
-- url     : https://prove2.me/theorems/90c2ce01-9e77-5270-9839-197cea40b5ff
-- title:
--   Cuspidal Spectrum: norm fin Avg Fun sub le
-- statement:
--   The Cuspidal Spectrum construction uses the norm fin Avg Fun sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L115-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L115-L127

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_finAvgFun_sub_le (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ}
    (hg : ∀ u : U, ∀ x, ‖g ((finOne K n u)⁻¹ * x) - g x‖ ≤ ε) (x : normOneGL K n) :
    ‖finAvgFun U hU g x - g x‖ ≤ ε := by sorry
