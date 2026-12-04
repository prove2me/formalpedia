-- Prove2me | Theorems.hex_65.hex_30.Thm_GroundTheory_ProfCoh_d_supExtend
-- name    : GroundTheory.ProfCoh.d_supExtend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:47:41.99776+00:00
-- url     : https://prove2.me/theorems/6530c5e8-3305-50d2-9f25-95c17e098d07
-- title:
--   Prof Coh: d sup Extend
-- statement:
--   The Prof Coh construction uses the d sup Extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L94-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L94-L115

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
variable {G : Type u} [Group G] {H V : Subgroup G} [hVn : V.Normal]

theorem GroundTheory.ProfCoh.d_supExtend {k : Type u} [CommRing k] (M : Rep.{u} k G) {n : ℕ} {c : (Fin n → H) → M}
    (hc : ConstOnCosets V c) (hfix : ∀ v ∈ V, ∀ x, M.ρ v (c x) = c x) :
    (inhomogeneousCochains.d (Rep.res (H ⊔ V).subtype M) n).hom (supExtend V c) =
      supExtend V ((inhomogeneousCochains.d (Rep.res H.subtype M) n).hom c) := by sorry
