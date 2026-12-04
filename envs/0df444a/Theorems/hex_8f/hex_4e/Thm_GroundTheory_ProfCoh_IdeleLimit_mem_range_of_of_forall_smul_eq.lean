-- Prove2me | Theorems.hex_8f.hex_4e.Thm_GroundTheory_ProfCoh_IdeleLimit_mem_range_of_of_forall_smul_eq
-- name    : GroundTheory.ProfCoh.IdeleLimit.mem_range_of_of_forall_smul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:50:20.597077+00:00
-- url     : https://prove2.me/theorems/8f4e2044-cf89-50bc-be04-08c15fd5c583
-- title:
--   Idele Limit: mem range of of forall smul eq
-- statement:
--   The Idele Limit construction uses the mem range of of forall smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Invariants.lean#L24-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Invariants.lean#L24-L50

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
open FiniteSubfield

theorem GroundTheory.ProfCoh.IdeleLimit.mem_range_of_of_forall_smul_eq (F : FiniteSubfield) (z : IdeleLimit)
    (hz : ∀ σ ∈ F.1.fixingSubgroup, σ • z = z) : z ∈ (of F).range := by sorry
