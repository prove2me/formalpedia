-- Prove2me | Theorems.hex_c8.hex_5a.Thm_GroundTheory_ProfCoh_infResShortComplex_mono_exact
-- name    : GroundTheory.ProfCoh.infResShortComplex_mono_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:27:03.148242+00:00
-- url     : https://prove2.me/theorems/c85ab5ec-7681-5290-8a10-41e6a7f4cc65
-- title:
--   Prof Coh: inf Res Short Complex mono exact
-- statement:
--   The Prof Coh construction uses the inf Res Short Complex mono exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L178-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L178-L184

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
variable [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.infResShortComplex_mono_exact (hN : IsClosed (N : Set G)) (n : ℕ) :
    ∀ (A : Rep.{u} k G) [IsDiscreteRep A],
      (∀ i, 0 < i → i < n + 1 → IsZero (cohomology (Rep.res N.subtype A) i)) →
        Mono (infResShortComplex A N n).f ∧ (infResShortComplex A N n).Exact := by sorry
