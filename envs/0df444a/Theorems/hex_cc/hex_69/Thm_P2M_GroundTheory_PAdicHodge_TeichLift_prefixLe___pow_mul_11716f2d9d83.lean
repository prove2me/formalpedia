-- Prove2me | Theorems.hex_cc.hex_69.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_prefixLe___pow_mul_11716f2d9d83
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_prefixLe___pow_mul_11716f2d9d83
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:47.291877+00:00
-- url     : https://prove2.me/theorems/cc699ffa-5f12-54fc-9eee-320f56d09000
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift prefix Le   pow mul 11716f2d9d83: P2 M Ground Theory PAdic Hodge Teich Lift prefix Le   pow mul 11716f2d9d83
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift prefix Le   pow mul 11716f2d9d83 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift prefix Le   pow mul 11716f2d9d83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L18-L25

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_prefixLe___pow_mul_11716f2d9d83 {D : Γ} {n : ℕ} {b : ℝ} (hD : T.PrefixLe D n b) (i : ℕ) :
    T.PrefixLe (T.π ^ i * D) n b := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«prefixLe_π_pow_mul» := P2M_GroundTheory_PAdicHodge_TeichLift_prefixLe___pow_mul_11716f2d9d83
