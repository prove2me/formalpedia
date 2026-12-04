-- Prove2me | Theorems.hex_97.hex_7f.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_finProj
-- name    : GroundTheory.Automorphic.MultiplicityOne.continuous_finProj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:45:06.737258+00:00
-- url     : https://prove2.me/theorems/977f366a-e26a-5029-8c26-ffcae9e0aae2
-- title:
--   Multiplicity One: continuous fin Proj
-- statement:
--   The Multiplicity One construction uses the continuous fin Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L52-L57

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

theorem GroundTheory.Automorphic.MultiplicityOne.continuous_finProj : Continuous (finProj K n) := by sorry
