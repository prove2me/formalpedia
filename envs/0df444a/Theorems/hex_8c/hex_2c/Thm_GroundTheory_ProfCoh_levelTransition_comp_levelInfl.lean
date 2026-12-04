-- Prove2me | Theorems.hex_8c.hex_2c.Thm_GroundTheory_ProfCoh_levelTransition_comp_levelInfl
-- name    : GroundTheory.ProfCoh.levelTransition_comp_levelInfl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:51.107465+00:00
-- url     : https://prove2.me/theorems/8c2c5541-fa37-5a75-9396-218f70161e9a
-- title:
--   Prof Coh: level Transition comp level Infl
-- statement:
--   The Prof Coh construction uses the level Transition comp level Infl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Levels.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Levels.lean#L81-L86

import Mathlib
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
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
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield}
variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]

theorem GroundTheory.ProfCoh.levelTransition_comp_levelInfl (n : ℕ) :
    levelTransition K F E n ≫ levelInfl K E n = levelInfl K F n := by sorry
