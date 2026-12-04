-- Prove2me | Theorems.hex_5f.hex_7c.Thm_GroundTheory_Automorphic_MultiplicityOne_finProj_eq_finOne
-- name    : GroundTheory.Automorphic.MultiplicityOne.finProj_eq_finOne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:57:54.793935+00:00
-- url     : https://prove2.me/theorems/5f7c4330-a203-57dc-9755-ca4ce1eceab3
-- title:
--   Multiplicity One: fin Proj eq fin One
-- statement:
--   The Multiplicity One construction uses the fin Proj eq fin One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L64-L66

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

theorem GroundTheory.Automorphic.MultiplicityOne.finProj_eq_finOne (u : AdelicGLn.integralFiniteGL K n) :
    finProj K n u = finOne K n u := by sorry
