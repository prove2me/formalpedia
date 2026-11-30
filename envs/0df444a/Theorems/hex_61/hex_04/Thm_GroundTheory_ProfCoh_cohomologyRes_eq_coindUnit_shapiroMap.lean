-- Prove2me | Theorems.hex_61.hex_04.Thm_GroundTheory_ProfCoh_cohomologyRes_eq_coindUnit_shapiroMap
-- name    : GroundTheory.ProfCoh.cohomologyRes_eq_coindUnit_shapiroMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:25:47.426704+00:00
-- url     : https://prove2.me/theorems/610427c1-7e4c-590d-8098-7c75cd77bc7b
-- title:
--   Prof Coh: cohomology Res eq coind Unit shapiro Map
-- statement:
--   The Prof Coh construction uses the cohomology Res eq coind Unit shapiro Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Shapiro.lean#L290-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Shapiro.lean#L290-L296

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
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
open CategoryTheory Limits Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G)
variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyRes_eq_coindUnit_shapiroMap (n : ℕ) :
    cohomologyRes A (U : Subgroup G) n =
      cohomologyMap (coindUnit (U : Subgroup G) A) n ≫
        shapiroMap U (Rep.res (U : Subgroup G).subtype A) n := by sorry
