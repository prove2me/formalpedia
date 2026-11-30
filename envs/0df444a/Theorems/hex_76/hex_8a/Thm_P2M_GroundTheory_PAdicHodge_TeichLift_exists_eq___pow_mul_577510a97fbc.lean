-- Prove2me | Theorems.hex_76.hex_8a.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:46:19.135139+00:00
-- url     : https://prove2.me/theorems/768a1c49-fce4-5727-aab2-299d476243c0
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul 577510a97fbc: P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul 577510a97fbc
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul 577510a97fbc construction uses the P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul 577510a97fbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L273-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L273-L291

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc {x : Γ} (hx : x ≠ 0) :
    ∃ (m : ℕ) (x' : Γ), x = T.π ^ m * x' ∧ T.red x' ≠ 0 ∧
      T.zcoeff x' = fun j => T.zcoeff x (j + m) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«exists_eq_π_pow_mul» := P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc
