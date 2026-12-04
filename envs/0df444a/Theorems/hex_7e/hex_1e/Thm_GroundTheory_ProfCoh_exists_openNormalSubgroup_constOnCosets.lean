-- Prove2me | Theorems.hex_7e.hex_1e.Thm_GroundTheory_ProfCoh_exists_openNormalSubgroup_constOnCosets
-- name    : GroundTheory.ProfCoh.exists_openNormalSubgroup_constOnCosets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:47:43.051164+00:00
-- url     : https://prove2.me/theorems/7e1ecc95-e2ca-5b39-b4cc-b13c906b8495
-- title:
--   Prof Coh: exists open Normal Subgroup const On Cosets
-- statement:
--   The Prof Coh construction uses the exists open Normal Subgroup const On Cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L130-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L130-L145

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

theorem GroundTheory.ProfCoh.exists_openNormalSubgroup_constOnCosets {H : Subgroup G} (hH : IsClosed (H : Set G))
    {n : ℕ} {c : (Fin n → H) → M} (hc : IsLocallyConstant c) :
    ∃ V : OpenNormalSubgroup G, ConstOnCosets (V : Subgroup G) c ∧
      ∀ v ∈ (V : Subgroup G), ∀ x, M.ρ v (c x) = c x := by sorry
