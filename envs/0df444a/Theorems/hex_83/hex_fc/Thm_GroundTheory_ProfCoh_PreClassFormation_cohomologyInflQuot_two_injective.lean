-- Prove2me | Theorems.hex_83.hex_fc.Thm_GroundTheory_ProfCoh_PreClassFormation_cohomologyInflQuot_two_injective
-- name    : GroundTheory.ProfCoh.PreClassFormation.cohomologyInflQuot_two_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:51:27.965125+00:00
-- url     : https://prove2.me/theorems/83fc927b-5cee-5329-9824-f06675ac9a46
-- title:
--   Pre Class Formation: cohomology Infl Quot two injective
-- statement:
--   The Pre Class Formation construction uses the cohomology Infl Quot two injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L150-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L150-L157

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
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
include hVU

theorem GroundTheory.ProfCoh.PreClassFormation.cohomologyInflQuot_two_injective : Function.Injective (cohomologyInflQuot C S 2).hom := by sorry
