-- Prove2me | Theorems.hex_ad.hex_eb.Thm_GroundTheory_ProfCoh_QZ_mk_zsmul
-- name    : GroundTheory.ProfCoh.QZ.mk_zsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:53:57.938194+00:00
-- url     : https://prove2.me/theorems/adebe1e1-8d4b-580d-8407-a7c8c37569cb
-- title:
--   QZ: mk zsmul
-- statement:
--   The QZ construction uses the mk zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L168-L169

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

theorem GroundTheory.ProfCoh.QZ.mk_zsmul (n : ℤ) (q : ℚ) : mk (n • q) = n • mk q := by sorry
