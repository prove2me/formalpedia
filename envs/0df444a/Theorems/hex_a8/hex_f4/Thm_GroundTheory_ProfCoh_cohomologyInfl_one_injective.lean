-- Prove2me | Theorems.hex_a8.hex_f4.Thm_GroundTheory_ProfCoh_cohomologyInfl_one_injective
-- name    : GroundTheory.ProfCoh.cohomologyInfl_one_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:44.852586+00:00
-- url     : https://prove2.me/theorems/a8f41b17-8e8f-4873-a3ec-b16f5e96d199
-- title:
--   Prof Coh: cohomology Infl one injective
-- statement:
--   The Prof Coh construction uses the cohomology Infl one injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L124-L130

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
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem GroundTheory.ProfCoh.cohomologyInfl_one_injective : Function.Injective (cohomologyInfl A N 1).hom := by sorry
