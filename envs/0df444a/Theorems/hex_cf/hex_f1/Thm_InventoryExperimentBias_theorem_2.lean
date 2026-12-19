-- Prove2me | Theorems.hex_cf.hex_f1.Thm_InventoryExperimentBias_theorem_2
-- name    : InventoryExperimentBias.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:12.354042+00:00
-- url     : https://prove2.me/theorems/cff1f2f6-d408-52a9-ae50-003d67667acb
-- title:
--   Theorem 2 — item-level-randomization bias
-- statement:
--   IR bias equals the complete difference of the treatment and control conditional mixed-assignment versus global-assignment $R^+$ contrasts, and it is nonnegative.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Theorem 2, p. 11

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

namespace InventoryExperimentBias

universe u

/-- Theorem 2: IR bias is exactly the two conditional mixed-versus-global `R⁺` contrasts and is
nonnegative. -/
theorem theorem_2 {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R) (E : Experiment N T)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S) :
    designBias E R (irWeight N T E.p) =
        conditionalRplusFormula S E (irWeight N T E.p) ∧
      0 ≤ designBias E R (irWeight N T E.p) := by sorry

end InventoryExperimentBias
