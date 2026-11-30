-- Prove2me | Theorems.hex_57.hex_18.Thm_P2M_GroundTheory_ProfCoh___mackeyIso_inv_0d002e5625ac
-- name    : P2M_GroundTheory_ProfCoh___mackeyIso_inv_0d002e5625ac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:46.073929+00:00
-- url     : https://prove2.me/theorems/57188250-ab8f-5baa-8f7d-48ddbc7bc352
-- title:
--   P2 M Ground Theory Prof Coh   mackey Iso inv 0d002e5625ac: P2 M Ground Theory Prof Coh   mackey Iso inv 0d002e5625ac
-- statement:
--   The P2 M Ground Theory Prof Coh   mackey Iso inv 0d002e5625ac construction uses the P2 M Ground Theory Prof Coh   mackey Iso inv 0d002e5625ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula.lean#L243-L247

import Mathlib
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula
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
open CategoryTheory Limits
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G) (N : Rep.{u} k U)
variable [Fintype (MackeyDoubleCoset U ι)]

theorem P2M_GroundTheory_ProfCoh___mackeyIso_inv_0d002e5625ac (d : MackeyDoubleCoset U ι) :
    biproduct.ι (fun d : MackeyDoubleCoset U ι => mackeySummand U ι N d.out) d ≫ (mackeyIso U ι N).inv =
      mackeyIncl U ι N d := by sorry

alias «GroundTheory».«ProfCoh».«ι_mackeyIso_inv» := P2M_GroundTheory_ProfCoh___mackeyIso_inv_0d002e5625ac
