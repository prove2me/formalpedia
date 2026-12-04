-- Prove2me | Theorems.hex_d7.hex_bb.Thm_GroundTheory_ProfCoh_levelCochains_injective
-- name    : GroundTheory.ProfCoh.levelCochains_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:45:22.411485+00:00
-- url     : https://prove2.me/theorems/d7bbbf4c-5d3f-57ef-8808-e6023267d983
-- title:
--   Prof Coh: level Cochains injective
-- statement:
--   The Prof Coh construction uses the level Cochains injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsColimit.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsColimit.lean#L38-L54

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_84.hex_36.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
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
variable (K : FiniteSubfield)
variable {K}

theorem GroundTheory.ProfCoh.levelCochains_injective (p : GLevel K) (m : ℕ) :
    Function.Injective ((levelCochainsInfl p).f m).hom := by sorry
