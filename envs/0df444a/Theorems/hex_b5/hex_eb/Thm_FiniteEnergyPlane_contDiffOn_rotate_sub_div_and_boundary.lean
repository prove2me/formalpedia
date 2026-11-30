-- Prove2me | Theorems.hex_b5.hex_eb.Thm_FiniteEnergyPlane_contDiffOn_rotate_sub_div_and_boundary
-- name    : FiniteEnergyPlane.contDiffOn_rotate_sub_div_and_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T22:03:11.043691+00:00
-- url     : https://prove2.me/theorems/b5eb247e-f6bf-5063-9a31-44c57b8d828c
-- title:
--   Twisted rotations of a smooth disk function with boundary lines R e^{2πikt} keep smoothness and the boundary lines
-- statement:
--   Let $D$ be the closed unit disk, $k\in\mathbb{Z}$, $\alpha\in\mathbb{R}$, and let $w$ be smooth on $D$ with $w(e^{2\pi it})\in\mathbb{R}\,e^{2\pi ikt}$ for all $t$. Then
--   $$q(z)=\frac{e^{-ik\alpha}\,w(e^{i\alpha}z)-w(z)}{\alpha}$$
--   is smooth on $D$ and $q(e^{2\pi it})\in\mathbb{R}\,e^{2\pi ikt}$ for all $t$.
--
--   Role: the boundary lines $\mathbb{R}\,e^{2\pi ikt}$ are invariant under the twisted rotations $w\mapsto e^{-ik\alpha}w(e^{i\alpha}\cdot)$, so this combination stays in the class of admissible functions.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $Dw$ is `fderiv ℝ w`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. $e^{i\alpha}$ is `Complex.exp ((α : ℂ) * Complex.I)` and $e^{-ik\alpha}$ is `Complex.exp (-((k : ℂ) * α) * Complex.I)`. The division is by `(α : ℂ)` (so $q=0$ when $\alpha=0$).
-- source:
--   Elementary real analysis

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `α ∈ ℝ`, and `w` smooth on the closed unit disk `D` with `w(e^{2πit}) ∈ ℝ e^{2πikt}`.
Then `z ↦ (e^{-ikα} w(e^{iα} z) - w(z)) / α` is smooth on `D` and also takes `e^{2πit}` into
`ℝ e^{2πikt}`. -/
theorem contDiffOn_rotate_sub_div_and_boundary (k : ℤ) (α : ℝ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hbd : ∀ t, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) :
    ContDiffOn ℝ ∞ (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (closedBall 0 1) ∧
      ∀ t, ∃ s : ℝ, (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * ccwLoop 1 t) - w (ccwLoop 1 t)) / (α : ℂ) =
          s • ccwLoop 1 t ^ k := by
  sorry

end FiniteEnergyPlane
