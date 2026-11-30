-- Prove2me | Theorems.hex_89.hex_a9.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
-- name    : FiniteEnergyPlane.hasLoopWind_ccwLoop_pow
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T15:06:45.967056+00:00
-- url     : https://prove2.me/theorems/89a9c906-e796-51c9-bf2c-a5a39ac431e1
-- title:
--   The loop $t\mapsto e^{2\pi i k t}$ has winding number $k$
-- statement:
--   For every $k\in\mathbb{N}$, the loop $t\mapsto (e^{2\pi i t})^k$ in $\mathbb{C}\setminus\{0\}$ has winding number $k$.
--
--   Role: the boundary condition $w(\zeta)\in\mathbb{R}\,\zeta^k$ on the unit circle is a totally real boundary condition of Maslov-type winding $k$, so results stated for loops of winding $k$ apply to it.
--
--   **Formalization Note** `ccwLoop 1 t = e^{2\pi i t}`; `HasLoopWind f k` means $f$ is continuous, $1$-periodic and nowhere zero with a continuous angle $\theta$, $f=|f|e^{i\theta}$, $\theta(1)-\theta(0)=2\pi k$.
-- source:
--   Standard

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The loop `t ↦ (e^{2πit})^k` has winding number `k`. -/
theorem hasLoopWind_ccwLoop_pow (k : ℕ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  sorry

end FiniteEnergyPlane
