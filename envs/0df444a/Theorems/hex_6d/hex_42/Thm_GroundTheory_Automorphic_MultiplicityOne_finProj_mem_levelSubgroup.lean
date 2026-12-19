-- Prove2me | Theorems.hex_6d.hex_42.Thm_GroundTheory_Automorphic_MultiplicityOne_finProj_mem_levelSubgroup
-- name    : GroundTheory.Automorphic.MultiplicityOne.finProj_mem_levelSubgroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:20:40.572668+00:00
-- url     : https://prove2.me/theorems/6d4288d9-9114-58ab-90d2-e4fe4fe5fc8b
-- title:
--   Multiplicity One: fin Proj mem level Subgroup
-- statement:
--   The Multiplicity One construction uses the fin Proj mem level Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteFactor.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteFactor.lean#L74-L77

import Mathlib
import Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c7.hex_3f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteFactor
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
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.MultiplicityOne.finProj_mem_levelSubgroup {U : Subgroup (AdelicGLn.FiniteAdelicGL K n)}
    {u : AdelicGLn.FiniteAdelicGL K n} (hu : u ∈ U) : finProj K n u ∈ levelSubgroup K n U := by sorry
