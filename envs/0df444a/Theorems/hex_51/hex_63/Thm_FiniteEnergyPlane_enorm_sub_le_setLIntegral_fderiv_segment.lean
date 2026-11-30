-- Prove2me | Theorems.hex_51.hex_63.Thm_FiniteEnergyPlane_enorm_sub_le_setLIntegral_fderiv_segment
-- name    : FiniteEnergyPlane.enorm_sub_le_setLIntegral_fderiv_segment
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T20:23:46.024643+00:00
-- url     : https://prove2.me/theorems/5163ac3e-60fc-5e3d-9ebd-ca02626aea12
-- title:
--   Increments of a C^1 function on the closed disk are bounded by the integral of its derivative along the segment
-- statement:
--   Let $D\subset\mathbb{C}$ be the closed unit disk and $u:D\to\mathbb{C}$ a $C^1$ function. For every $x\in D$ and every $z$ in the open disk,
--   $$|u(z)-u(x)|\le\int_0^1\big\|Du\big(x+t(z-x)\big)\big\|\,|z-x|\,dt .$$
--
--   Role: a pointwise integral bound for increments of $C^1$ functions on the closed disk along segments, valid up to the boundary; used for Sobolev-type estimates on the disk.
--
--   **Formalization Note** $C^1$ on $D$ is `ContDiffOn ℝ 1 u (closedBall 0 1)`, $Du$ is `fderiv ℝ u` with the operator norm, and the inequality is stated with extended norms `‖·‖ₑ` and a lower Lebesgue integral over `Set.Ioo 0 1`.
-- source:
--   Fundamental theorem of calculus along segments (standard; e.g. L. C. Evans, Partial Differential Equations, 2nd ed., AMS (2010), proof of Theorem 5.6.4)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- For `u` of class `C¹` on the closed unit disk, `x` in the closed disk and `z` in the open disk,
`|u z - u x| ≤ ∫₀¹ |Du(x + t (z - x))| |z - x| dt`. -/
theorem enorm_sub_le_setLIntegral_fderiv_segment {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) {x z : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖u z - u x‖ₑ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (z - x))‖ₑ * ‖z - x‖ₑ := by
  sorry

end FiniteEnergyPlane
