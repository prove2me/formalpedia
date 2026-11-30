-- Prove2me | Theorems.hex_bd.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_exists_pow_eq_radius
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_pow_eq_radius
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:20:36.72373+00:00
-- url     : https://prove2.me/theorems/bd69e522-db5f-5303-af6d-af4e270f4a69
-- title:
--   Teich Lift: exists pow eq radius
-- statement:
--   The Teich Lift construction uses the exists pow eq radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L115-L118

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_pow_eq_radius {Q : ℕ} (hQ : 1 ≤ Q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ ^ Q = ρ := by sorry
