-- Prove2me | Theorems.hex_99.hex_e4.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_pow_le
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_pow_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:23:41.623353+00:00
-- url     : https://prove2.me/theorems/99e47e8a-2dd1-5af1-805c-848f1a51e066
-- title:
--   Teich Lift: gauss Norm pow le
-- statement:
--   The Teich Lift construction uses the gauss Norm pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L66-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L66-L94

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_pow_le {b : T.B} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (h : ∀ n, ‖T.coeffB b n‖ ≤ θ) {Q : ℕ} (hQ : 1 ≤ Q) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    gaussNorm (T.coeffB b) σ ^ Q ≤ θ ^ (Q - 1) * gaussNorm (T.coeffB b) (σ ^ Q) := by sorry
