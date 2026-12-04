-- Prove2me | Theorems.hex_75.hex_c1.Thm_GroundTheory_ProfCoh_supExtend_inclusion
-- name    : GroundTheory.ProfCoh.supExtend_inclusion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:55.132548+00:00
-- url     : https://prove2.me/theorems/75c12e1a-25a7-5178-9943-eae9ba3b3088
-- title:
--   Prof Coh: sup Extend inclusion
-- statement:
--   The Prof Coh construction uses the sup Extend inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L78-L80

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

theorem GroundTheory.ProfCoh.supExtend_inclusion {X : Type*} {n : ℕ} {c : (Fin n → H) → X} (hc : ConstOnCosets V c)
    (y : Fin n → H) : supExtend V c (fun i => Subgroup.inclusion le_sup_left (y i)) = c y := by sorry
