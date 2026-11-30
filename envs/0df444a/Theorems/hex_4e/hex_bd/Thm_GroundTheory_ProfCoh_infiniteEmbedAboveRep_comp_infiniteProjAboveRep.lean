-- Prove2me | Theorems.hex_4e.hex_bd.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_infiniteProjAboveRep
-- name    : GroundTheory.ProfCoh.infiniteEmbedAboveRep_comp_infiniteProjAboveRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:30:55.634502+00:00
-- url     : https://prove2.me/theorems/4ebd7c7a-3e19-5e52-858d-30ba554c5611
-- title:
--   Prof Coh: infinite Embed Above Rep comp infinite Proj Above Rep
-- statement:
--   The Prof Coh construction uses the infinite Embed Above Rep comp infinite Proj Above Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Infinite.lean#L122-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Infinite.lean#L122-L131

import Mathlib
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_c4.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Finite
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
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
open CategoryTheory Limits NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
open scoped NumberField.LiesOver
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : InfinitePlace K)

theorem GroundTheory.ProfCoh.infiniteEmbedAboveRep_comp_infiniteProjAboveRep :
    infiniteEmbedAboveRep (L := L) v ≫ infiniteProjAboveRep (L := L) v = 𝟙 _ := by sorry
