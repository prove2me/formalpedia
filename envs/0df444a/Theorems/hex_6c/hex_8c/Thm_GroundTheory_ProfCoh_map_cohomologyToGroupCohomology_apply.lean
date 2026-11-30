-- Prove2me | Theorems.hex_6c.hex_8c.Thm_GroundTheory_ProfCoh_map_cohomologyToGroupCohomology_apply
-- name    : GroundTheory.ProfCoh.map_cohomologyToGroupCohomology_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:54:10.791417+00:00
-- url     : https://prove2.me/theorems/6c8cedfd-dfcc-5bdc-88a9-cafe608b1273
-- title:
--   Prof Coh: map cohomology To Group Cohomology apply
-- statement:
--   The Prof Coh construction uses the map cohomology To Group Cohomology apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L106-L114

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

theorem GroundTheory.ProfCoh.map_cohomologyToGroupCohomology_apply (n : ℕ)
    (y : cohomology (A.quotientToInvariants N) n) :
    (groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n).hom
        ((cohomologyToGroupCohomology (A.quotientToInvariants N) n).hom y) =
      (cohomologyToGroupCohomology A n).hom ((cohomologyInfl A N n).hom y) := by sorry
