-- Prove2me | Theorems.hex_93.hex_2e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___pow_dac862aae13e
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptE___pow_dac862aae13e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:51:16.834939+00:00
-- url     : https://prove2.me/theorems/932ef54f-a5cc-4486-8391-1dcff25724c0
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt E   pow dac862aae13e: P2 M Ground Theory PAdic Hodge Teich Lift pt E   pow dac862aae13e
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt E   pow dac862aae13e construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt E   pow dac862aae13e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L76-L81

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptE___pow_dac862aae13e (N : ℕ) : T.ptE hξ (T.π ^ N) = T.ptPi hξ ^ N := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptE_π_pow» := P2M_GroundTheory_PAdicHodge_TeichLift_ptE___pow_dac862aae13e
