-- Prove2me | Theorems.hex_98.hex_d2.Thm_FiniteEnergyPlane_disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow
-- name    : FiniteEnergyPlane.disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T21:14:56.780734+00:00
-- url     : https://prove2.me/theorems/98d22344-3ab7-4bc0-b205-473dc00cf481
-- title:
--   Uniform limits of approximate solutions of the disk problem with boundary lines R e^{2πikt} are C^m when the right side is
-- statement:
--   Let $D$ be the closed unit disk, $k\in\mathbb{Z}$, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, $p>2$ and $m\in\mathbb{N}$. Let $f$ be $C^m$ on $D$ and smooth on the open disk. Suppose $w_n:D\to\mathbb{C}$ are smooth with $w_n(e^{2\pi it})\in\mathbb{R}\,e^{2\pi ikt}$ for all $t$ and $n$,
--   $$\big\|\partial_sw_n+i\,\partial_tw_n+A\,w_n-f\big\|_{L^p}\to0\quad(\text{norm over the open disk}),$$
--   and $w_n\to v$ uniformly on $D$. Then $v$ is $C^m$ on $D$.
--
--   Role: finite-order regularity up to the boundary for the linear Cauchy–Riemann operator with the standard boundary lines $\mathbb{R}\,e^{2\pi ikt}$; for smooth $f$ it gives smoothness of $v$ on $D$.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), the residual norm is `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. Uniform convergence is `TendstoUniformlyOn` on the closed ball.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `A` a smooth real-linear zeroth-order term on the closed unit disk `D`, `p > 2`
and `m ∈ ℕ`, and let `f` be `C^m` on `D` and smooth on the open disk. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ e^{2πikt}` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open
disk) and converge uniformly on `D` to `v`, then `v` is `C^m` on `D`. -/
theorem disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (m : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ m f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ m v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
