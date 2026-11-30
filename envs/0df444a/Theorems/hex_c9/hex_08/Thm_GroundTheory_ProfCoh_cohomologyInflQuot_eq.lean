-- Prove2me | Theorems.hex_c9.hex_08.Thm_GroundTheory_ProfCoh_cohomologyInflQuot_eq
-- name    : GroundTheory.ProfCoh.cohomologyInflQuot_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:30:25.012924+00:00
-- url     : https://prove2.me/theorems/c9084d6d-f053-40fc-a514-e158f98104d5
-- title:
--   Prof Coh: cohomology Infl Quot eq
-- statement:
--   The Prof Coh construction uses the cohomology Infl Quot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L242-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L242-L249

import Mathlib
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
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
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] {U V : Subgroup G} [(V.subgroupOf U).Normal]
  (C : Rep.{u} k G) [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.cohomologyInflQuot_eq (hVU : V ≤ U) (S : Subgroup (U ⧸ V.subgroupOf U)) (n : ℕ) :
    cohomologyInflQuot C S n =
      cohomologyMapAlong (quotPreimageEquiv S).toMonoidHom (continuous_quotPreimageEquiv S)
          (quotPreimageInvHom C hVU S) n ≫
        cohomologyInfl (Rep.res (quotPreimage U V S).subtype C)
          (V.subgroupOf (quotPreimage U V S)) n := by sorry
