-- Prove2me | Theorems.hex_6e.hex_1b.Thm_O3_euclideanEstimate_oneStep
-- name    : O3.euclideanEstimate_oneStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:27:36.006808+00:00
-- url     : https://prove2.me/theorems/6e1b8a70-3a8e-4177-92b7-fc89fae41476
-- title:
--   O3: euclidean Estimate one Step
-- statement:
--   One accepted actual step closes with exact cancellation
--   `a_(k+1)^2=A_(k+1)`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanGap.lean#L47-L154
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanGap.lean#L47-L154

import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Definitions.hex_e2.hex_0a.Def_O3_Stage8EuclideanRadius
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
set_option autoImplicit true
open O3

theorem O3.euclideanEstimate_oneStep {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (hM : 0 < M) (k : ℕ)
    (hprev : euclideanA k *
        P.f (euclideanEstimateState P M k).accelerated ≤
      euclideanEstimateMinimum P M k)
    (hguard : (euclideanEstimateGuard P M k).Holds) :
    euclideanA (k + 1) *
        P.f (euclideanEstimateState P M (k + 1)).accelerated ≤
      euclideanEstimateMinimum P M (k + 1) := by sorry
