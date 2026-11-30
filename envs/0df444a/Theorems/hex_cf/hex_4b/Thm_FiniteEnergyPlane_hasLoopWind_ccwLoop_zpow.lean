-- Prove2me | Theorems.hex_cf.hex_4b.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_zpow
-- name    : FiniteEnergyPlane.hasLoopWind_ccwLoop_zpow
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T22:03:10.115412+00:00
-- url     : https://prove2.me/theorems/cf4be9b0-9681-57c8-9ef1-48dc1399b905
-- title:
--   The loop t ↦ e^{2πikt} has winding number k for every integer k
-- statement:
--   For every $k\in\mathbb{Z}$, the loop $t\mapsto (e^{2\pi it})^k$ is a continuous $1$-periodic loop in $\mathbb{C}\setminus\{0\}$ with winding number $k$.
--
--   Role: the integer-exponent version of the winding number of the standard loops, needed for boundary lines $\mathbb{R}\,e^{2\pi ikt}$ with negative $k$.
--
--   **Formalization Note** $e^{2\pi it}$ is `ccwLoop 1 t`, the power is `zpow`, and the winding number is `HasLoopWind`.
-- source:
--   Elementary real analysis

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- For every integer `k`, the loop `t ↦ (e^{2πit})^k` has winding number `k`. -/
theorem hasLoopWind_ccwLoop_zpow (k : ℤ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  sorry

end FiniteEnergyPlane
