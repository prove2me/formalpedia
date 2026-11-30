-- Prove2me | Theorems.hex_4d.hex_21.Thm_GroundTheory_ProfCoh_degZeroMap_id
-- name    : GroundTheory.ProfCoh.degZeroMap_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:51.533912+00:00
-- url     : https://prove2.me/theorems/4d21bbd6-3c27-5f5d-b5ad-e4e5a3204624
-- title:
--   Prof Coh: deg Zero Map id
-- statement:
--   The Prof Coh construction uses the deg Zero Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L29-L33

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]

theorem GroundTheory.ProfCoh.degZeroMap_id (E : ModuleCat.{u} k) : degZeroMap (𝟙 E) = 𝟙 _ := by sorry
