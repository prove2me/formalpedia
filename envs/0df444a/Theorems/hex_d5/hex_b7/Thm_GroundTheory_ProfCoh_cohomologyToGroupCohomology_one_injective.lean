-- Prove2me | Theorems.hex_d5.hex_b7.Thm_GroundTheory_ProfCoh_cohomologyToGroupCohomology_one_injective
-- name    : GroundTheory.ProfCoh.cohomologyToGroupCohomology_one_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:02.487642+00:00
-- url     : https://prove2.me/theorems/d5b7bc11-d6ec-57ce-9854-a370513b79e9
-- title:
--   Prof Coh: cohomology To Group Cohomology one injective
-- statement:
--   The Prof Coh construction uses the cohomology To Group Cohomology one injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L50-L63

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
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
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyToGroupCohomology_one_injective :
    Function.Injective (cohomologyToGroupCohomology A 1).hom := by sorry
