-- Prove2me | Theorems.hex_69.hex_49.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_toB_symm_algebraMap
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_symm_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:17.055357+00:00
-- url     : https://prove2.me/theorems/6949317f-38f4-5a59-a96c-0fdf06a27179
-- title:
--   Teich Frob: to B symm algebra Map
-- statement:
--   The Teich Frob construction uses the to B symm algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L416-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L416-L418

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_symm_algebraMap (x : Γ) :
    F.toB.symm (algebraMap Γ T.B x) = algebraMap Γ T.B (F.φ.symm x) := by sorry
