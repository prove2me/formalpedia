-- Prove2me | Theorems.hex_9e.hex_f3.Thm_GroundTheory_ProfCoh_cohomologyResLE_comp
-- name    : GroundTheory.ProfCoh.cohomologyResLE_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:24.049151+00:00
-- url     : https://prove2.me/theorems/9ef3b428-fced-5918-98f9-c906fee5c510
-- title:
--   Prof Coh: cohomology Res LE comp
-- statement:
--   The Prof Coh construction uses the cohomology Res LE comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L99-L102

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyResLE_comp {U V W : Subgroup G} (hVU : V ≤ U) (hWV : W ≤ V) (n : ℕ) :
    cohomologyResLE A hVU n ≫ cohomologyResLE A hWV n = cohomologyResLE A (hWV.trans hVU) n := by sorry
