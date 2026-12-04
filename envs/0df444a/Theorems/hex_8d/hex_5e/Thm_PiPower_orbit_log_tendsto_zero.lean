-- Prove2me | Theorems.hex_8d.hex_5e.Thm_PiPower_orbit_log_tendsto_zero
-- name    : PiPower.orbit_log_tendsto_zero
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:09.333881+00:00
-- url     : https://prove2.me/theorems/8d5ec1a3-dd36-5bfd-b114-70d10ad55a63
-- title:
--   Subexponential orbit separation implies a vanishing normalized logarithm
-- statement:
--   Suppose that for every $\varepsilon>0$ the nearest-integer distance of $b^n x$ is eventually greater than $b^{-\varepsilon n}$. For $b\ge2$, its negative logarithm divided by $n\log b$ tends to zero.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPiOrbitLog.lean#L20-L43

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.orbit_log_tendsto_zero {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (havoid : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ) ^ (-(ε * n)) < nearestIntegerDistance ((b : ℝ) ^ n * x)) :
    Tendsto (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * x)) /
      ((n : ℝ) * Real.log b)) atTop (𝓝 0) := by sorry
