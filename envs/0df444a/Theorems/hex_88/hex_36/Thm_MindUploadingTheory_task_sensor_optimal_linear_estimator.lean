-- Prove2me | Theorems.hex_88.hex_36.Thm_MindUploadingTheory_task_sensor_optimal_linear_estimator
-- name    : MindUploadingTheory.task_sensor_optimal_linear_estimator
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:12:45.565946+00:00
-- url     : https://prove2.me/theorems/8836a1bc-8a07-5be4-a4a9-5773c1fd7d6a
-- title:
--   The covariance update realizes the unique optimal linear task estimator
-- statement:
--   Completing the full task-risk quadratic yields the posterior-covariance risk plus a positive squared distance from the unique optimal linear coefficient. Nonlinear Bayes optimality requires Gaussian assumptions and is not asserted here.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
open scoped BigOperators

namespace MindUploadingTheory

theorem task_sensor_optimal_linear_estimator (n k : ℕ)
    (C : Fin n → Fin n → ℝ) (K : Fin k → Fin n → ℝ)
    (c : Fin n → ℝ) (noise : ℝ)
    (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x, 0 ≤ covQuadratic C x) (hnoise : 0 < noise) :
    ∀ a : Fin k → ℝ,
      linearSensorRisk C K c noise a =
        taskCovarianceRisk (sensorCovariance C c noise) K +
          (noise + covQuadratic C c) *
            ∑ r, (a r - (∑ i, K r i * covAction C c i) / (noise + covQuadratic C c))^2
      ∧ (linearSensorRisk C K c noise a = taskCovarianceRisk (sensorCovariance C c noise) K ↔
        ∀ r, a r = (∑ i, K r i * covAction C c i) / (noise + covQuadratic C c)) := by sorry

end MindUploadingTheory
