-- Prove2me | Theorems.hex_4e.hex_01.Thm_PiNormality_SmoothDenominators_scaled_orbit_distance
-- name    : PiNormality.SmoothDenominators.scaled_orbit_distance
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:43:06.133501+00:00
-- url     : https://prove2.me/theorems/4e01f3b8-96f1-5ad9-b818-6272025b4091
-- title:
--   Orbit-distance estimates for integral multiples of pi
-- statement:
--   Assume the power-denominator bounds in every base. For $b\ge2$, a positive integer $H$ and $\varepsilon>0$, the distance from $b^n H\pi$ to every integer is greater than $b^{-\varepsilon n}$ for all sufficiently large $n$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchScaledOrbit.lean#L7-L32

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators

theorem PiNormality.SmoothDenominators.scaled_orbit_distance (powerBound : ∀ b ≥ 2, RestrictedComparison.PowerDenominatorLowerBound b)
    {b H : ℕ} (hb : 2 ≤ b) (hH : 0 < H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      (b : ℝ) ^ (-(ε * n)) < |(b : ℝ) ^ n * ((H : ℝ) * Real.pi) - (p : ℝ)| := by sorry
