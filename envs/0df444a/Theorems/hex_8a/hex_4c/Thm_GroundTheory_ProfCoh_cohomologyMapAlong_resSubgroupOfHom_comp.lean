-- Prove2me | Theorems.hex_8a.hex_4c.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_resSubgroupOfHom_comp
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_resSubgroupOfHom_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:08:58.171713+00:00
-- url     : https://prove2.me/theorems/8a4c90e4-7d8c-5e3e-8f44-5ba6c319fe9f
-- title:
--   Prof Coh: cohomology Map Along res Subgroup Of Hom comp
-- statement:
--   The Prof Coh construction uses the cohomology Map Along res Subgroup Of Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/CorestrictionDefs.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/CorestrictionDefs.lean#L26-L32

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
variable {U V : Subgroup G} (h : V ≤ U) (A : Rep.{u} k G)
variable [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyMapAlong_resSubgroupOfHom_comp (n : ℕ) :
    cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n ≫
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
        (continuous_subgroupOfEquivOfLe h) (resSubgroupOfInvHom h A) n = 𝟙 _ := by sorry
