-- Prove2me | Theorems.hex_5c.hex_f4.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEvalB___876396cf0ecd
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptEvalB___876396cf0ecd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:51:35.832247+00:00
-- url     : https://prove2.me/theorems/5cf4cad1-a040-46ea-849d-f3feb2f415aa
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt Eval B   876396cf0ecd: P2 M Ground Theory PAdic Hodge Teich Lift pt Eval B   876396cf0ecd
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt Eval B   876396cf0ecd construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt Eval B   876396cf0ecd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L653-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L653-L654

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptEvalB___876396cf0ecd : T.ptEvalB hξ (algebraMap Γ T.B ξ) = 0 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptEvalB_ξ» := P2M_GroundTheory_PAdicHodge_TeichLift_ptEvalB___876396cf0ecd
