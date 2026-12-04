-- Prove2me | Theorems.hex_8b.hex_b9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archProj_inv_mul_finOne
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archProj_inv_mul_finOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:11:14.992215+00:00
-- url     : https://prove2.me/theorems/8bb9ca4c-9813-5502-9be4-7b228da2ba6b
-- title:
--   Cuspidal Spectrum: arch Proj inv mul fin One
-- statement:
--   The Cuspidal Spectrum construction uses the arch Proj inv mul fin One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L118-L122

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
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
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.archProj_inv_mul_finOne (A : ArchUnits K n) (u : AdelicGLn.integralFiniteGL K n) :
    (archProj K n A)⁻¹ * finOne K n u = finOne K n u * (archProj K n A)⁻¹ := by sorry
