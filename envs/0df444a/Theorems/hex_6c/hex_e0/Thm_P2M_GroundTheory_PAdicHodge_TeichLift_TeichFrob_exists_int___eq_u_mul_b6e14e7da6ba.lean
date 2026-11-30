-- Prove2me | Theorems.hex_6c.hex_e0.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_int___eq_u_mul_b6e14e7da6ba
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_int___eq_u_mul_b6e14e7da6ba
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:22.833045+00:00
-- url     : https://prove2.me/theorems/6ce0ae92-dc6d-4c81-be2c-4653c84a68e6
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists int   eq u mul b6e14e7da6ba: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists int   eq u mul b6e14e7da6ba
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists int   eq u mul b6e14e7da6ba construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists int   eq u mul b6e14e7da6ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedUnif.lean#L31-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedUnif.lean#L31-L77

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_int___eq_u_mul_b6e14e7da6ba [IsAlgClosed L] (ha : 0 < F.a) :
    ∃ y ∈ T.int, ‖T.red y‖ = 1 ∧ F.φ y = F.u * y := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«exists_int_φ_eq_u_mul» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_int___eq_u_mul_b6e14e7da6ba
