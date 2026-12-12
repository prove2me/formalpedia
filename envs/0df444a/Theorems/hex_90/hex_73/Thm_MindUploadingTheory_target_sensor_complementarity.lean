-- Prove2me | Theorems.hex_90.hex_73.Thm_MindUploadingTheory_target_sensor_complementarity
-- name    : MindUploadingTheory.target_sensor_complementarity
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:12:55.70956+00:00
-- url     : https://prove2.me/theorems/9073638e-0db8-5050-b32c-a3163464d7da
-- title:
--   Independent sensor noise does not ensure diminishing returns for target risk
-- statement:
--   An explicit two-state-component, two-sensor example has target variances 1,1,2/3,3/5; adding the nuisance-only sensor increases the later useful sensor's marginal value. Mutual-information sensor guarantees therefore cannot be copied to this objective without checking them.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
open scoped BigOperators

namespace MindUploadingTheory

theorem target_sensor_complementarity :
    let C : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let K : Fin 1 → Fin 2 → ℝ := fun _ i => if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    let v : Fin 2 → ℝ := fun _ => 1
    taskCovarianceRisk C K = 1 ∧
    taskCovarianceRisk (sensorCovariance C u 1) K = 1 ∧
    taskCovarianceRisk (sensorCovariance C v 1) K = 2/3 ∧
    taskCovarianceRisk (sensorCovariance (sensorCovariance C u 1) v 1) K = 3/5 ∧
    taskCovarianceRisk C K - taskCovarianceRisk (sensorCovariance C v 1) K <
      taskCovarianceRisk (sensorCovariance C u 1) K -
        taskCovarianceRisk (sensorCovariance (sensorCovariance C u 1) v 1) K := by sorry

end MindUploadingTheory
