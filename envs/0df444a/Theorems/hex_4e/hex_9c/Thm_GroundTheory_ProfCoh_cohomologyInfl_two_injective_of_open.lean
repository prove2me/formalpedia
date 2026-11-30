-- Prove2me | Theorems.hex_4e.hex_9c.Thm_GroundTheory_ProfCoh_cohomologyInfl_two_injective_of_open
-- name    : GroundTheory.ProfCoh.cohomologyInfl_two_injective_of_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:35.838799+00:00
-- url     : https://prove2.me/theorems/4e9cfed5-0ab4-5afd-ad6f-e8822a4b27e3
-- title:
--   Prof Coh: cohomology Infl two injective of open
-- statement:
--   The Prof Coh construction uses the cohomology Infl two injective of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L57-L63

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) [IsDiscreteRep A] {U V : Subgroup G} (hU : IsOpen (U : Set G))
  (hV : IsOpen (V : Set G)) (hVU : V ≤ U) [(V.subgroupOf U).Normal]
include hU hV hVU

theorem GroundTheory.ProfCoh.cohomologyInfl_two_injective_of_open (h1 : IsZero (cohomology (Rep.res V.subtype A) 1)) :
    Function.Injective (cohomologyInfl (Rep.res U.subtype A) (V.subgroupOf U) 2).hom := by sorry
