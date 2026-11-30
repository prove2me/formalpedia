-- Prove2me | Theorems.hex_c4.hex_18.Thm_GroundTheory_ProfCoh_QZ_addOrderOf_mk_one_div
-- name    : GroundTheory.ProfCoh.QZ.addOrderOf_mk_one_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:02.573973+00:00
-- url     : https://prove2.me/theorems/c418041c-8e56-4b30-a9a1-b0ec909e7f85
-- title:
--   QZ: add Order Of mk one div
-- statement:
--   The QZ construction uses the add Order Of mk one div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L177-L179

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
open GroundTheory.ProfCoh.QZ

theorem GroundTheory.ProfCoh.QZ.addOrderOf_mk_one_div {n : ℕ} (hn : 0 < n) : addOrderOf (mk (1 / n)) = n := by sorry
