-- Prove2me | Theorems.hex_ae.hex_9d.Thm_GroundTheory_ProfCoh_isDiscreteRep_coindFixedRep
-- name    : GroundTheory.ProfCoh.isDiscreteRep_coindFixedRep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:12.535849+00:00
-- url     : https://prove2.me/theorems/ae9d1897-f99d-5d85-a86d-d1f34f615c3c
-- title:
--   Prof Coh: is Discrete Rep coind Fixed Rep
-- statement:
--   The Prof Coh construction uses the is Discrete Rep coind Fixed Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Subgroup.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Subgroup.lean#L111-L113

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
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
open CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {k : Type u} [CommRing k] (H V : Subgroup G) [hVn : V.Normal] (A : Rep.{u} k H)
omit [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.isDiscreteRep_coindFixedRep (hV : IsOpen (V : Set G)) :
    IsDiscreteRep (coindFixedRep H V A) := by sorry
