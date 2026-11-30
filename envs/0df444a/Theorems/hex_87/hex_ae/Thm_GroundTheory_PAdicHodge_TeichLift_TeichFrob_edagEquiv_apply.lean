-- Prove2me | Theorems.hex_87.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagEquiv_apply
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.edagEquiv_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:49:04.543657+00:00
-- url     : https://prove2.me/theorems/87aee645-d514-4c6e-83d2-481784fc3cd7
-- title:
--   Teich Frob: edag Equiv apply
-- statement:
--   The Teich Frob construction uses the edag Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L504-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L504-L504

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.edagEquiv_apply (b : T.Edag) : (F.edagEquiv b : T.B) = F.toB (b : T.B) := by sorry
