-- Prove2me | Theorems.hex_a7.hex_cb.Thm_GroundTheory_ProfCoh_shortExact_map_quotientToInvariants_coindShortComplex
-- name    : GroundTheory.ProfCoh.shortExact_map_quotientToInvariants_coindShortComplex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:21.080106+00:00
-- url     : https://prove2.me/theorems/a7cb7d14-d2fe-59a5-8692-2af6225bcf5a
-- title:
--   Prof Coh: short Exact map quotient To Invariants coind Short Complex
-- statement:
--   The Prof Coh construction uses the short Exact map quotient To Invariants coind Short Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L110-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L110-L135

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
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
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem GroundTheory.ProfCoh.shortExact_map_quotientToInvariants_coindShortComplex
    (h1 : IsZero (cohomology (Rep.res N.subtype A) 1)) :
    ((coindShortComplex A).map (Rep.quotientToInvariantsFunctor k N)).ShortExact := by sorry
