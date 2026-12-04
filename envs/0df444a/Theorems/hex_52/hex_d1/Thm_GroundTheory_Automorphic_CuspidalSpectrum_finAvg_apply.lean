-- Prove2me | Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:24:52.150419+00:00
-- url     : https://prove2.me/theorems/52d1bba0-ab61-5359-a8d7-75f3a2fb6f47
-- title:
--   Cuspidal Spectrum: fin Avg apply
-- statement:
--   The Cuspidal Spectrum construction uses the fin Avg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L103-L104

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (x : normOneGL K n) : finAvg U hU g x = finAvgFun U hU g x := by sorry

attribute [defeq] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
