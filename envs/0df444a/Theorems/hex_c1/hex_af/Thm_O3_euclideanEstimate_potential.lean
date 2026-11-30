-- Prove2me | Theorems.hex_c1.hex_af.Thm_O3_euclideanEstimate_potential
-- name    : O3.euclideanEstimate_potential
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:27:57.752703+00:00
-- url     : https://prove2.me/theorems/c1af888a-c51f-4288-920a-94aef19d4c26
-- title:
--   O3: euclidean Estimate potential
-- statement:
--   The source vector estimate-sequence invariant on the actual accepted
--   prefix.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanGap.lean#L158-L173
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanGap.lean#L158-L173

import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Definitions.hex_e2.hex_0a.Def_O3_Stage8EuclideanRadius
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
set_option autoImplicit true
open O3

theorem O3.euclideanEstimate_potential {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (hM : 0 < M) : ∀ m,
    EuclideanEstimateAccepted P M m →
      euclideanA m * P.f (euclideanEstimateState P M m).accelerated ≤
        euclideanEstimateMinimum P M m := by sorry
