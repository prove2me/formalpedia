-- Prove2me | Theorems.hex_9c.hex_09.Thm_GroundTheory_Automorphic_MultiplicityOne_exists_archProj_mul_finProj
-- name    : GroundTheory.Automorphic.MultiplicityOne.exists_archProj_mul_finProj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:58:12.632162+00:00
-- url     : https://prove2.me/theorems/9c09cde6-85f2-56eb-a41b-b6b8e46000ee
-- title:
--   Multiplicity One: exists arch Proj mul fin Proj
-- statement:
--   The Multiplicity One construction uses the exists arch Proj mul fin Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L76-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L76-L98

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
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
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.MultiplicityOne.exists_archProj_mul_finProj (x : normOneGL K n) :
    ∃ (A : ArchUnits K n) (u : AdelicGLn.FiniteAdelicGL K n), archProj K n A * finProj K n u = x := by sorry
