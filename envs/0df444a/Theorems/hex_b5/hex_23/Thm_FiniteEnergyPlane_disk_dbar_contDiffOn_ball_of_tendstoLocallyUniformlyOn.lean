-- Prove2me | Theorems.hex_b5.hex_23.Thm_FiniteEnergyPlane_disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn
-- name    : FiniteEnergyPlane.disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T21:14:49.016852+00:00
-- url     : https://prove2.me/theorems/b523736b-5b0f-568e-a16f-06ce4626966a
-- title:
--   Locally uniform limits of approximate solutions of a linear Cauchy-Riemann equation on the disk are smooth exact solutions
-- statement:
--   Let $B$ be the open unit disk, $A$ a smooth map from $B$ to the real-linear endomorphisms of $\mathbb{C}$, $f$ smooth on $B$, and $p>2$. Suppose $w_n:B\to\mathbb{C}$ are smooth,
--   $$\big\|\partial_sw_n+i\,\partial_tw_n+A\,w_n-f\big\|_{L^p(B)}\to0,$$
--   and $w_n\to v$ locally uniformly on $B$. Then $v$ is smooth on $B$ and $\partial_sv+i\,\partial_tv+A\,v=f$ on $B$.
--
--   Role: interior regularity for the linear Cauchy–Riemann operator with a real-linear zeroth-order term; it turns locally uniform limits of approximate solutions into exact smooth solutions.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), the residual norm is `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. Locally uniform convergence is `TendstoLocallyUniformlyOn` on `ball 0 1`; no boundary condition is assumed.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `A` be a smooth real-linear zeroth-order term and `f` a smooth function on the open unit
disk, and `p > 2`. If smooth `w_n` on the open disk satisfy
`‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open disk) and converge locally uniformly
on the open disk to `v`, then `v` is smooth on the open disk and `∂ₛv + i ∂ₜv + A v = f` there. -/
theorem disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) :
    ContDiffOn ℝ ∞ v (ball 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ := by
  sorry

end FiniteEnergyPlane
