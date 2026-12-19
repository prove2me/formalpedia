-- Prove2me | Theorems.hex_7b.hex_cc.Thm_InventoryExperimentBias_theorem_3
-- name    : InventoryExperimentBias.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:49.019113+00:00
-- url     : https://prove2.me/theorems/7bcc03c1-0a82-5ef2-b91f-9115e5356e57
-- title:
--   Theorem 3 — pairwise-randomization bias and comparison with IR
-- statement:
--   PR bias equals both full conditional mixed-versus-global $R^+$ contrasts minus the conditional ordering-cost-weighted leftover contrast through period $T-1$. It is at most IR bias.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Theorem 3, p. 11

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

namespace InventoryExperimentBias

universe u

/-- Theorem 3: PR bias has both conditional `R⁺` terms and the `T-1` conditional leftover term,
and is at most IR bias. -/
theorem theorem_3 {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R) (E : Experiment N T)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S) :
    designBias E R (prWeight N T E.p) =
        conditionalRplusFormula S E (prWeight N T E.p) -
          conditionalLeftoverFormula S E (prWeight N T E.p) ∧
      designBias E R (prWeight N T E.p) ≤ designBias E R (irWeight N T E.p) := by sorry

end InventoryExperimentBias
