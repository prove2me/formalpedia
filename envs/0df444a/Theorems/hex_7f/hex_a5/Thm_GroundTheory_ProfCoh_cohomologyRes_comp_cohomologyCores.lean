-- Prove2me | Theorems.hex_7f.hex_a5.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyCores
-- name    : GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyCores
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:25:58.689196+00:00
-- url     : https://prove2.me/theorems/7fa51629-4b2e-5dd3-9607-119bb4282a58
-- title:
--   Prof Coh: cohomology Res comp cohomology Cores
-- statement:
--   The Prof Coh construction uses the cohomology Res comp cohomology Cores property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Shapiro.lean#L318-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Shapiro.lean#L318-L321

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

theorem GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyCores (n : ℕ) :
    cohomologyRes A (U : Subgroup G) n ≫ cohomologyCores U A n = (U : Subgroup G).index • 𝟙 _ := by sorry
