-- Prove2me | Theorems.hex_5c.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_exists_limit_gaussNorm
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_limit_gaussNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:03.341895+00:00
-- url     : https://prove2.me/theorems/5cb59434-47a5-4896-bda0-3b0df6bca005
-- title:
--   Teich Lift: exists limit gauss Norm
-- statement:
--   The Teich Lift construction uses the exists limit gauss Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L181-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L181-L271

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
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
variable [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.exists_limit_gaussNorm {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {x : ℕ → Γ}
    (hx : ∀ k, ConvergesAt (T.zcoeff (x k)) ρ)
    (hc : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, gaussNorm (T.zcoeff (x k - x l)) ρ ≤ ε) :
    (∀ m, CauchySeq fun k => T.coeff (x k) m) ∧ ConvergesAt (T.zcoeff (T.coeffLim x)) ρ ∧
      ∀ ε > 0, ∃ N, ∀ k ≥ N, gaussNorm (T.zcoeff (x k - T.coeffLim x)) ρ ≤ ε := by sorry
