-- Prove2me | Theorems.hex_4e.hex_3d.Thm_GroundTheory_ProfCoh_fiveTerm_exact
-- name    : GroundTheory.ProfCoh.fiveTerm_exact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:45:17.691316+00:00
-- url     : https://prove2.me/theorems/4e3d533f-6ecb-4cde-a9c9-e2aaa19d02cb
-- title:
--   Prof Coh: five Term exact
-- statement:
--   The Prof Coh construction uses the five Term exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction.lean#L16-L43

import Mathlib
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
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
  [CompactSpace G] [TotallyDisconnectedSpace G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))

theorem GroundTheory.ProfCoh.fiveTerm_exact :
    Function.Injective (cohomologyInfl A N 1).hom ∧
      LinearMap.range (cohomologyInfl A N 1).hom = LinearMap.ker (cohomologyResInv A N) ∧
      LinearMap.range (cohomologyResInv A N) = LinearMap.ker (transgression A N hN) ∧
      LinearMap.range (transgression A N hN) = LinearMap.ker (cohomologyInfl A N 2).hom := by sorry
