-- Prove2me | Theorems.hex_4f.hex_1c.Thm_GroundTheory_ProfCoh_cohomologyCoresLE_eq
-- name    : GroundTheory.ProfCoh.cohomologyCoresLE_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:08:57.884265+00:00
-- url     : https://prove2.me/theorems/4f1cd0d7-7f43-573c-b161-3aaca4d54114
-- title:
--   Prof Coh: cohomology Cores LE eq
-- statement:
--   The Prof Coh construction uses the cohomology Cores LE eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/CorestrictionDefs.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/CorestrictionDefs.lean#L49-L54

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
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
variable [CompactSpace G] (C : Rep.{u} k G) [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.cohomologyCoresLE_eq {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyCoresLE C h n =
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).toMonoidHom
          (continuous_subgroupOfEquivOfLe _) (resSubgroupOfInvHom _ C) n ≫
        cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) n := by sorry
