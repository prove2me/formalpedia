-- Prove2me | Theorems.hex_65.hex_f8.Thm_RoughSurfaceScattering_laplace_double_layer_near_bound
-- name    : RoughSurfaceScattering.laplace_double_layer_near_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T23:28:19.798561+00:00
-- url     : https://prove2.me/theorems/65f890d0-3a08-5e6c-9b13-51a8702c3fe3
-- title:
--   Uniform bound of the absolute Laplace double-layer integral near the boundary
-- statement:
--   Let $0<\lambda\le1$ and let $D_0$ be a bounded $C^{2,\lambda}$ domain. There exist $r_0>0$ and $K_0$ such that for every $x\in D_0$ with $\operatorname{dist}(x,\partial D_0)<r_0$,
--   $$\int_{\partial D_0}\left|\frac{\partial\Phi_0(x,y)}{\partial n(y)}\right|ds(y)\le K_0,$$
--   where $\Phi_0(x,y)=\frac1{2\pi}\log\frac1{|x-y|}$ and $n$ is the outward unit normal.
--   *Proof sketch.*
--   1. Cover $\partial D_0$ by finitely many charts in which $\partial D_0$ is the graph of a $C^2$ function $g$ with $|g'|,|g''|\le L$.
--   2. For $x$ within $r_0$ of the boundary, let $x^*$ be a nearest boundary point and $h=|x-x^*|$. Then $\partial_{n(y)}\Phi_0(x,y)=\frac{(x-y)\cdot n(y)}{2\pi|x-y|^2}$, with $|(x^*-y)\cdot n(y)|\le L|x^*-y|^2$ and $|x-y|\ge c(h+|x^*-y|)$.
--   3. Hence $|\partial_n\Phi_0|\le C\left(\frac{h}{h^2+t^2}+1\right)$ in the arc-length parameter $t$ from $x^*$. Integrating over $t\in\mathbb R$ gives a bound independent of $h$; far arcs contribute at most $C|\partial D_0|$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.3; uniform boundedness of the absolute double-layer integral for C^2 boundaries: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, proof of Theorem 3.1 / Lemma 3.x (the kernel bound |(x-y).n(y)| <= L|x-y|^2 on C^2 boundaries); R. Kress, Linear Integral Equations, Sec. 6.3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem laplace_double_layer_near_bound (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (D0 : Set R2) (hD0 : IsC2LambdaDomain lam D0) :
    ∃ r0 > (0 : ℝ), ∃ K0 : ℝ, ∀ x ∈ D0, Metric.infDist x (frontier D0) < r0 →
      ∫ y, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖
        ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)) ≤ K0 := by
  sorry

end RoughSurfaceScattering
