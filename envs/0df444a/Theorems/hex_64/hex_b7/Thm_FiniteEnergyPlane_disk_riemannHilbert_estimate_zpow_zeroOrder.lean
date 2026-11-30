-- Prove2me | Theorems.hex_64.hex_b7.Thm_FiniteEnergyPlane_disk_riemannHilbert_estimate_zpow_zeroOrder
-- name    : FiniteEnergyPlane.disk_riemannHilbert_estimate_zpow_zeroOrder
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T22:03:11.101502+00:00
-- url     : https://prove2.me/theorems/64b78c86-1f59-5424-b728-22a9bc6cdd2a
-- title:
--   W^{1,p} estimate on the disk with boundary lines R e^{2πikt} and a real-linear zeroth-order term
-- statement:
--   Let $D$ be the closed unit disk, $k\in\mathbb{Z}$, $1<p<\infty$, and $A$ a continuous map from $D$ to the real-linear endomorphisms of $\mathbb{C}$. There is a constant $C$ such that every $C^1$ function $w$ on $D$ with $w(e^{2\pi it})\in\mathbb{R}\,e^{2\pi ikt}$ for all $t$, and every measurable $g$, satisfy
--   $$\|Dw\|_{L^p}\le C\big(\|\partial_sw+i\,\partial_tw+A\,w-g\|_{L^p}+\|g\|_{L^p}+\|w\|_{L^p}\big),$$
--   with all norms over the open disk.
--
--   Role: the a priori estimate for the linear Cauchy–Riemann operator with a zeroth-order term and the boundary lines $\mathbb{R}\,e^{2\pi ikt}$, in the form used for approximate solutions with a prescribed right side $g$.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $Dw$ is `fderiv ℝ w`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. $A$ is `ContinuousOn` on `closedBall 0 1` with values in `ℂ →L[ℝ] ℂ`; $g$ is `AEStronglyMeasurable` for the restricted measure.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the regularity up to the boundary)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `1 < p < ∞`, and `A` a continuous real-linear zeroth-order term on the closed unit disk `D`.
There is a constant `C` such that every `C¹` function `w` on `D` with `w(e^{2πit}) ∈ ℝ e^{2πikt}` and every
a.e.-strongly measurable `g` satisfy
`‖Dw‖_{L^p} ≤ C (‖∂ₛw + i ∂ₜw + A w - g‖_{L^p} + ‖g‖_{L^p} + ‖w‖_{L^p})` (norms on the open disk). -/
theorem disk_riemannHilbert_estimate_zpow_zeroOrder (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) →
      ∀ g : ℂ → ℂ, AEStronglyMeasurable g (volume.restrict (ball 0 1)) →
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) +
          eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
