-- Prove2me | Theorems.hex_5b.hex_f5.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyInflQuot
-- name    : GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyInflQuot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:32.14153+00:00
-- url     : https://prove2.me/theorems/5bf52521-f763-5d30-9a8a-33c0845d606e
-- title:
--   Prof Coh: cohomology Res comp cohomology Infl Quot
-- statement:
--   The Prof Coh construction uses the cohomology Res comp cohomology Infl Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L210-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L210-L218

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

theorem GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyInflQuot (S : Subgroup (U ⧸ V.subgroupOf U)) (n : ℕ) :
    cohomologyRes ((Rep.res U.subtype C).quotientToInvariants (V.subgroupOf U)) S n ≫
        cohomologyInflQuot C S n =
      cohomologyInfl (Rep.res U.subtype C) (V.subgroupOf U) n ≫
        cohomologyResLE C (quotPreimage_le S) n := by sorry
