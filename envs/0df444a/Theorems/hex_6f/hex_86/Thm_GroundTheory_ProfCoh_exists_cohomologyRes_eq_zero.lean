-- Prove2me | Theorems.hex_6f.hex_86.Thm_GroundTheory_ProfCoh_exists_cohomologyRes_eq_zero
-- name    : GroundTheory.ProfCoh.exists_cohomologyRes_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:48:58.500251+00:00
-- url     : https://prove2.me/theorems/6f8614b6-1c29-5b19-8393-cb3f3e8251e2
-- title:
--   Prof Coh: exists cohomology Res eq zero
-- statement:
--   The Prof Coh construction uses the exists cohomology Res eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L187-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L187-L245

import Mathlib
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (M : Rep.{u} k G) [IsDiscreteRep M]

theorem GroundTheory.ProfCoh.exists_cohomologyRes_eq_zero {H : Subgroup G} (hH : IsClosed (H : Set G)) (q : ℕ)
    (x : cohomology M (q + 1)) (hx : (cohomologyRes M H (q + 1)).hom x = 0) :
    ∃ (U : Subgroup G) (_ : IsOpen (U : Set G)) (_ : H ≤ U),
      (cohomologyRes M U (q + 1)).hom x = 0 := by sorry
