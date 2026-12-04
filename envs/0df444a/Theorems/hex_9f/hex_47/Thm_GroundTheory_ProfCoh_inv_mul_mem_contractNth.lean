-- Prove2me | Theorems.hex_9f.hex_47.Thm_GroundTheory_ProfCoh_inv_mul_mem_contractNth
-- name    : GroundTheory.ProfCoh.inv_mul_mem_contractNth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:36.73104+00:00
-- url     : https://prove2.me/theorems/9f477e0f-db67-5fa0-9894-a893b5a743a5
-- title:
--   Prof Coh: inv mul mem contract Nth
-- statement:
--   The Prof Coh construction uses the inv mul mem contract Nth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Closed.lean#L40-L47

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

theorem GroundTheory.ProfCoh.inv_mul_mem_contractNth {n : ℕ} (j : Fin (n + 1)) {g g' : Fin (n + 1) → G}
    (h : ∀ i, (g i)⁻¹ * g' i ∈ V) (i : Fin n) :
    (Fin.contractNth j (· * ·) g i)⁻¹ * Fin.contractNth j (· * ·) g' i ∈ V := by sorry
