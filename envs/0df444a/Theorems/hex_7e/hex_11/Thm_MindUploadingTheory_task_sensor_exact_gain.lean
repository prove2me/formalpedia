-- Prove2me | Theorems.hex_7e.hex_11.Thm_MindUploadingTheory_task_sensor_exact_gain
-- name    : MindUploadingTheory.task_sensor_exact_gain
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:12:34.682322+00:00
-- url     : https://prove2.me/theorems/7e11d9c6-6a33-5d8d-b5f4-b48facbe7641
-- title:
--   Exact marginal sensor value depends on the target directions
-- statement:
--   For a symmetric positive-semidefinite covariance and positive observation noise, target-risk reduction is exactly the squared target covariance with the sensor divided by its observation variance.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
open scoped BigOperators

namespace MindUploadingTheory

theorem task_sensor_exact_gain (n k : ℕ)
    (C : Fin n → Fin n → ℝ) (K : Fin k → Fin n → ℝ)
    (c : Fin n → ℝ) (noise : ℝ)
    (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x, 0 ≤ covQuadratic C x) (hnoise : 0 < noise) :
    taskCovarianceRisk C K - taskCovarianceRisk (sensorCovariance C c noise) K =
      (∑ a, (∑ i, K a i * covAction C c i)^2) / (noise + covQuadratic C c) := by sorry

end MindUploadingTheory
