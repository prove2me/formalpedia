-- Prove2me | Theorems.hex_7a.hex_0c.Thm_GroundTheory_ProfCoh_cohomologyResLE_eq
-- name    : GroundTheory.ProfCoh.cohomologyResLE_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:09.594186+00:00
-- url     : https://prove2.me/theorems/7a0cbf07-425e-5b1b-989c-eea3a550d1c3
-- title:
--   Prof Coh: cohomology Res LE eq
-- statement:
--   The Prof Coh construction uses the cohomology Res LE eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormationDefs.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormationDefs.lean#L40-L43

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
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
variable (A : Rep.{u} k G)
variable [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyResLE_eq {U V : Subgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyResLE A h n = cohomologyMapAlong (Subgroup.inclusion h)
      (continuous_subgroup_inclusion h) (resResHom A h) n := by sorry
