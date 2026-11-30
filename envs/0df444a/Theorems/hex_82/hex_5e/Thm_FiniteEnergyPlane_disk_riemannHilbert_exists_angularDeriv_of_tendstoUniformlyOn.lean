-- Prove2me | Theorems.hex_82.hex_5e.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn
-- name    : FiniteEnergyPlane.disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T21:14:49.457227+00:00
-- url     : https://prove2.me/theorems/825e3a60-e156-5053-adc8-f15deb793767
-- title:
--   The twisted angular derivative of a uniform limit of approximate disk solutions is again such a limit
-- statement:
--   Let $D$ be the closed unit disk, $k\in\mathbb{Z}$, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, $p>2$, and $f$ a function that is $C^1$ on $D$ and smooth on the open disk. Suppose $w_n:D\to\mathbb{C}$ are smooth with $w_n(e^{2\pi it})\in\mathbb{R}\,e^{2\pi ikt}$ for all $t$ and $n$,
--   $$\big\|\partial_sw_n+i\,\partial_tw_n+A\,w_n-f\big\|_{L^p}\to0\quad(\text{norm over the open disk}),$$
--   and $w_n\to v$ uniformly on $D$. Then for every $z\in D$ the twisted angular derivative
--   $$u(z)=\frac{d}{d\alpha}\Big|_{\alpha=0}e^{-ik\alpha}\,v(e^{i\alpha}z)$$
--   exists, $u$ is continuous on $D$, and there are smooth $w'_j:D\to\mathbb{C}$ with $w'_j(e^{2\pi it})\in\mathbb{R}\,e^{2\pi ikt}$, $w'_j\to u$ uniformly on $D$ and
--   $$\big\|\partial_sw'_j+i\,\partial_tw'_j+A\,w'_j-F\big\|_{L^p}\to0,\qquad F=\Theta f-i(k+1)(f-Av)-(\Theta A)\,v-A(ik\,v),$$
--   where $\Theta g(z)=Dg(z)(iz)$ is the angular derivative, taken within $D$.
--
--   Role: regularity up to the boundary for the boundary value problem with boundary lines $\mathbb{R}\,e^{2\pi ikt}$: the angular derivative of a limit of approximate solutions is again such a limit, with an explicit right-hand side.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), the residual norm is `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. The angular derivative is a `HasDerivAt` in the real variable $\alpha$ at $0$ for every `z ∈ closedBall 0 1`; $\Theta f(z)$ is `fderivWithin ℝ f (closedBall 0 1) z (Complex.I * z)` and $(\Theta A)(z)$ is `fderivWithin ℝ A (closedBall 0 1) z (Complex.I * z)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `A` a smooth real-linear zeroth-order term on the closed unit disk `D`, `p > 2`,
and `f` a function that is `C¹` on `D` and smooth on the open disk. Let smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ e^{2πikt}` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open
disk) and converge uniformly on `D` to `v`. Then for every `z ∈ D` the twisted angular derivative
`u(z) = d/dα|_{α=0} e^{-ikα} v(e^{iα} z)` exists, `u` is continuous on `D`, and `u` is the uniform
limit on `D` of smooth `w'_j` with `w'_j(e^{2πit}) ∈ ℝ e^{2πikt}` and
`‖∂ₛw'_j + i ∂ₜw'_j + A w'_j - F‖_{L^p} → 0`, where, with `Θg(z) = Dg(z)(iz)` (derivatives
within `D`),
`F = Θf - i(k+1)(f - A v) - (ΘA) v - A(ik v)`. -/
theorem disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ∃ u : ℂ → ℂ, ContinuousOn u (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
        (fun α : ℝ => Complex.exp (-((k : ℂ) * α) * Complex.I) *
          v (Complex.exp ((α : ℂ) * Complex.I) * z)) (u z) 0) ∧
      ∃ w' : ℕ → ℂ → ℂ, (∀ j, ContDiffOn ℝ ∞ (w' j) (closedBall 0 1)) ∧
        (∀ j t, ∃ s : ℝ, w' j (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) ∧
        Tendsto (fun j => eLpNorm
          (fun ζ => ds (w' j) ζ + Complex.I * dt (w' j) ζ + A ζ (w' j ζ) -
            (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
              Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
              fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
              A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1))) atTop (𝓝 0) ∧
        TendstoUniformlyOn w' u atTop (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
