-- Prove2me | Theorems.hex_59.hex_2b.Thm_GroundTheory_ProfCoh_levelCochains_comp
-- name    : GroundTheory.ProfCoh.levelCochains_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:04:41.005463+00:00
-- url     : https://prove2.me/theorems/592ba152-7c34-569b-995c-9a0c8c64f9be
-- title:
--   Prof Coh: level Cochains comp
-- statement:
--   The Prof Coh construction uses the level Cochains comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Levels.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Levels.lean#L65-L79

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

theorem GroundTheory.ProfCoh.levelCochains_comp :
    cochainsMapAlong (levelRestrict K F E) continuous_levelRestrict (levelMap K F E) ≫
      cochainsMapAlong restrictHom continuous_restrictHom (levelMor K E) =
      cochainsMapAlong restrictHom continuous_restrictHom (levelMor K F) := by sorry
