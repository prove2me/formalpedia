-- Prove2me | Theorems.hex_ae.hex_1d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:08:36.263638+00:00
-- url     : https://prove2.me/theorems/ae1de456-3ad1-4f17-87fe-29d252147316
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt E   c7280f445e1e: P2 M Ground Theory PAdic Hodge Teich Lift pt E   c7280f445e1e
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt E   c7280f445e1e construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt E   c7280f445e1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L601-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L601-L604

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e : T.ptE hξ (ξ : Γ) = 0 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptE_ξ» := P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e
