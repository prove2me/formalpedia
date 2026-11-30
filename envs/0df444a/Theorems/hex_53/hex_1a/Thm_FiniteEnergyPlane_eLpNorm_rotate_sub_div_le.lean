-- Prove2me | Theorems.hex_53.hex_1a.Thm_FiniteEnergyPlane_eLpNorm_rotate_sub_div_le
-- name    : FiniteEnergyPlane.eLpNorm_rotate_sub_div_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T22:03:11.32423+00:00
-- url     : https://prove2.me/theorems/531aef2d-47d8-50d8-8da9-103fe26d9a65
-- title:
--   L^p bound for twisted rotation increments of a C^1 function on the disk
-- statement:
--   Let $k\in\mathbb{Z}$, $1\le p<\infty$, $\alpha\ne0$, and let $w$ be $C^1$ on the closed unit disk. Then, with norms over the open disk,
--   $$\Big\|\frac{e^{-ik\alpha}\,w(e^{i\alpha}\cdot)-w}{\alpha}\Big\|_{L^p}\le\|Dw\|_{L^p}+|k|\,\|w\|_{L^p}.$$
--
--   Role: a bound, uniform in $\alpha$, for the increments of $w$ under the twisted rotations $w\mapsto e^{-ik\alpha}w(e^{i\alpha}\cdot)$ in terms of the $W^{1,p}$ norm.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $Dw$ is `fderiv ℝ w`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. $e^{i\alpha}$ is `Complex.exp ((α : ℂ) * Complex.I)` and $e^{-ik\alpha}$ is `Complex.exp (-((k : ℂ) * α) * Complex.I)`. $|k|$ is `‖(k : ℂ)‖₊` and the division is by `(α : ℂ)`.
-- source:
--   Elementary real analysis

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `1 ≤ p < ∞`, `α ≠ 0`, and `w` a `C¹` function on the closed unit disk. Then, with norms on the
open disk,
`‖(e^{-ikα} w(e^{iα} ·) - w) / α‖_{L^p} ≤ ‖Dw‖_{L^p} + |k| ‖w‖_{L^p}`. -/
theorem eLpNorm_rotate_sub_div_le (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) (α : ℝ) (hα : α ≠ 0) :
    eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        (‖(k : ℂ)‖₊ : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  sorry

end FiniteEnergyPlane
