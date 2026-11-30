-- Prove2me | Theorems.hex_76.hex_ca.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_finiteProjAboveRep
-- name    : GroundTheory.ProfCoh.infiniteEmbedAboveRep_comp_finiteProjAboveRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:30:44.034399+00:00
-- url     : https://prove2.me/theorems/76ca6935-6df4-5793-b7da-dbd707a7e9fb
-- title:
--   Prof Coh: infinite Embed Above Rep comp finite Proj Above Rep
-- statement:
--   The Prof Coh construction uses the infinite Embed Above Rep comp finite Proj Above Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Infinite.lean#L144-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Infinite.lean#L144-L153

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

theorem GroundTheory.ProfCoh.infiniteEmbedAboveRep_comp_finiteProjAboveRep (v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    infiniteEmbedAboveRep (L := L) v ≫ finiteProjAboveRep (L := L) v' = 0 := by sorry
