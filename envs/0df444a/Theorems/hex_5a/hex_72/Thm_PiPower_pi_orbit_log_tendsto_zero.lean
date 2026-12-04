-- Prove2me | Theorems.hex_5a.hex_72.Thm_PiPower_pi_orbit_log_tendsto_zero
-- name    : PiPower.pi_orbit_log_tendsto_zero
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:15.427898+00:00
-- url     : https://prove2.me/theorems/5a723386-458d-55e9-8ee2-07f84d66be92
-- title:
--   A vanishing normalized logarithm for the orbit of pi
-- statement:
--   For every integer $b\ge2$, the sequence $-\log\|b^n\pi\|/(n\log b)$ tends to zero, where the double bars denote the distance to the nearest integer.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPiOrbitLog.lean#L45-L55

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.pi_orbit_log_tendsto_zero (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * Real.pi)) /
      ((n : ℝ) * Real.log b)) atTop (𝓝 0) := by sorry
