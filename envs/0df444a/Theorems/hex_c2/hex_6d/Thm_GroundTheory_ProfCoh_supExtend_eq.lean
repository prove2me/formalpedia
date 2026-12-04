-- Prove2me | Theorems.hex_c2.hex_6d.Thm_GroundTheory_ProfCoh_supExtend_eq
-- name    : GroundTheory.ProfCoh.supExtend_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:07.180214+00:00
-- url     : https://prove2.me/theorems/c26d0b6a-a267-56c6-b121-91444659568c
-- title:
--   Prof Coh: sup Extend eq
-- statement:
--   The Prof Coh construction uses the sup Extend eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L73-L76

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

theorem GroundTheory.ProfCoh.supExtend_eq {X : Type*} {n : ℕ} {c : (Fin n → H) → X} (hc : ConstOnCosets V c)
    (x : Fin n → ↥(H ⊔ V)) (y : Fin n → H) (hxy : ∀ i, ((y i : G))⁻¹ * (x i : G) ∈ V) :
    supExtend V c x = c y := by sorry
