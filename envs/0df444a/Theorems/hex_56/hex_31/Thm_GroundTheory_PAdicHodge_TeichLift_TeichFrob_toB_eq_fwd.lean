-- Prove2me | Theorems.hex_56.hex_31.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_toB_eq_fwd
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_eq_fwd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:23:44.302525+00:00
-- url     : https://prove2.me/theorems/56316a71-7947-5f31-bfef-e906ed0d044c
-- title:
--   Teich Frob: to B eq fwd
-- statement:
--   The Teich Frob construction uses the to B eq fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L168-L169

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_eq_fwd (c : ℕ) (z : T.B) : F.toB z = algebraMap Γ T.B T.π ^ c * F.fwd c z := by sorry
