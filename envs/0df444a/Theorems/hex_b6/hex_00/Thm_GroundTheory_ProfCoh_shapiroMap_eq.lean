-- Prove2me | Theorems.hex_b6.hex_00.Thm_GroundTheory_ProfCoh_shapiroMap_eq
-- name    : GroundTheory.ProfCoh.shapiroMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:20.599965+00:00
-- url     : https://prove2.me/theorems/b60040fc-d6a9-5d3b-9f0e-b10608893bb4
-- title:
--   Prof Coh: shapiro Map eq
-- statement:
--   The Prof Coh construction uses the shapiro Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L163-L166

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_25.hex_f6.Def_GroundTheory_ProfiniteCohomology_CoinducedModules
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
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
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (U : OpenSubgroup G) (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B]

theorem GroundTheory.ProfCoh.shapiroMap_eq (n : ℕ) :
    shapiroMap U B n = cohomologyMapAlong (U : Subgroup G).subtype
      (continuous_subgroup_subtype _) (coindEvalOne (U : Subgroup G) B) n := by sorry
