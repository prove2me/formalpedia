-- Prove2me | Theorems.hex_49.hex_fc.Thm_GroundTheory_GroupCoh_tateAcyclic_res_res_iff
-- name    : GroundTheory.GroupCoh.tateAcyclic_res_res_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:02:27.530236+00:00
-- url     : https://prove2.me/theorems/49fc668c-28ab-518e-800a-4dd1c4c84b27
-- title:
--   Group Coh: tate Acyclic res res iff
-- statement:
--   The Group Coh construction uses the tate Acyclic res res iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivial.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivial.lean#L48-L63

import Mathlib
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
import Definitions.hex_49.hex_55.Def_GroundTheory_TateCohomology_CoresRes
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
universe u
variable {k G : Type u} [CommRing k] [Group G]

theorem GroundTheory.GroupCoh.tateAcyclic_res_res_iff (A : Rep.{u} k G) (S : Subgroup G) (T : Subgroup S) [Fintype T]
    (U : Subgroup G) [Fintype U] (hU : T.map S.subtype = U) :
    TateAcyclic (res T.subtype (res S.subtype A)) ↔ TateAcyclic (res U.subtype A) := by sorry
