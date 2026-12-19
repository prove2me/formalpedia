-- Prove2me | Theorems.hex_4a.hex_90.Thm_InventoryExperimentBias_theorem_5
-- name    : InventoryExperimentBias.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:10:38.064245+00:00
-- url     : https://prove2.me/theorems/4a907259-985b-5f7d-8b29-6a45a162adb1
-- title:
--   Theorem 5 — asymptotic unbiasedness of IR
-- statement:
--   Under Scenario 2, Assumption 1, and Assumptions 3--8, item-level-randomization bias converges to zero.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Theorem 5, p. 14

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open Filter Topology

namespace InventoryExperimentBias

universe u

/-- Theorem 5: IR bias converges to zero. -/
theorem theorem_5 {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (hScenario : ScenarioTwo S) (hA1 : MeanFieldAssumptionOne S)
    (hA3 : AssumptionThree S) (hA4 : AssumptionFour S) (hA5 : AssumptionFive D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (hA8 : AssumptionEight A6 A7) :
    Tendsto (scenarioTwoIRBias S) atTop (𝓝 0) := by sorry

end InventoryExperimentBias
