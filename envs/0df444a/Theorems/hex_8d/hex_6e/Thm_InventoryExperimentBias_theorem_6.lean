-- Prove2me | Theorems.hex_8d.hex_6e.Thm_InventoryExperimentBias_theorem_6
-- name    : InventoryExperimentBias.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:13:11.460073+00:00
-- url     : https://prove2.me/theorems/8d6e316d-92ea-59d3-b4ca-57a44bcced1a
-- title:
--   Theorem 6 — asymptotically nonnegative PR bias
-- statement:
--   PR bias minus SW bias converges to zero. Consequently, their limiting inferiors are equal and nonnegative; no separate convergence of either bias is asserted.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Theorem 6, p. 14

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open Filter Topology

namespace InventoryExperimentBias

universe u

/-- Theorem 6: PR-minus-SW bias converges to zero, and their liminfs coincide and are nonnegative. -/
theorem theorem_6 {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (hScenario : ScenarioTwo S) (hA1 : MeanFieldAssumptionOne S)
    (hA3 : AssumptionThree S) (hA4 : AssumptionFour S) (hA5 : AssumptionFive D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (hA8 : AssumptionEight A6 A7) :
    Tendsto (fun N => scenarioTwoPRBias S N - scenarioTwoSWBias S N) atTop (𝓝 0) ∧
      Filter.liminf (scenarioTwoPRBias S) atTop =
        Filter.liminf (scenarioTwoSWBias S) atTop ∧
      0 ≤ Filter.liminf (scenarioTwoSWBias S) atTop := by sorry

end InventoryExperimentBias
