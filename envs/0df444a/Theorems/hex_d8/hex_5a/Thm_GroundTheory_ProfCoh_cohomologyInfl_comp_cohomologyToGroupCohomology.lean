-- Prove2me | Theorems.hex_d8.hex_5a.Thm_GroundTheory_ProfCoh_cohomologyInfl_comp_cohomologyToGroupCohomology
-- name    : GroundTheory.ProfCoh.cohomologyInfl_comp_cohomologyToGroupCohomology
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:39.173133+00:00
-- url     : https://prove2.me/theorems/d85af33c-a730-546d-a906-d56e282ee998
-- title:
--   Prof Coh: cohomology Infl comp cohomology To Group Cohomology
-- statement:
--   The Prof Coh construction uses the cohomology Infl comp cohomology To Group Cohomology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/Naturality.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/Naturality.lean#L66-L70

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem GroundTheory.ProfCoh.cohomologyInfl_comp_cohomologyToGroupCohomology (n : ℕ) :
    cohomologyInfl A N n ≫ cohomologyToGroupCohomology A n =
      cohomologyToGroupCohomology (A.quotientToInvariants N) n ≫
        groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n := by sorry
