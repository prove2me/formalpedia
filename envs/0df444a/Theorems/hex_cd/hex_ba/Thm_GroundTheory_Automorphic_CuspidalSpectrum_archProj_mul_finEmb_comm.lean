-- Prove2me | Theorems.hex_cd.hex_ba.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archProj_mul_finEmb_comm
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archProj_mul_finEmb_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:14:46.78018+00:00
-- url     : https://prove2.me/theorems/cdbaf86e-d052-5f34-8f90-8b3faf8b340c
-- title:
--   Cuspidal Spectrum: arch Proj mul fin Emb comm
-- statement:
--   The Cuspidal Spectrum construction uses the arch Proj mul fin Emb comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L99-L103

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archProj_mul_finEmb_comm (A : ArchUnits K n) (u : AdelicGLn.FiniteAdelicGL K n) :
    (archProj K n A : AdelicGLn.AdelicGL K n) * finEmb K n u =
      finEmb K n u * archProj K n A := by sorry
