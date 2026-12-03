-- Prove2me | Theorems.hex_a6.hex_2b.Thm_RoughSurfaceScattering_incData_point_diffquot
-- name    : RoughSurfaceScattering.incData_point_diffquot
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T06:39:17.99794+00:00
-- url     : https://prove2.me/theorems/a62bc035-01ec-5a14-b4b3-66fcfb09ff93
-- title:
--   Differentiability of point-source data in the source position (Hölder norms)
-- statement:
--   Let $z\in D^+$, $\nu\in\mathbb R^2$, $0<\alpha<1$, and let $g(y)$ be the TSP data of the incident point source $\Phi_k(\cdot,y)$. Then for small $t\ne0$ the difference quotient $t^{-1}(g(z-t\nu)-g(z))-g^{\rm dip}$ lies in $BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$, where $g^{\rm dip}$ is the data of the dipole $\nabla_x\Phi_k(\cdot,z)\cdot\nu$, and its norm tends to $0$ as $t\to0$.
--   *Proof idea.* $\Phi_k(x,y)$ is smooth for $x\in\Gamma$ and $y$ near $z$, which is at positive distance from $\Gamma$. By Taylor's formula in $y$ with uniform bounds on third derivatives, the error is $O(t)$ in the sup norms of the data, its surface gradient and its normal derivative, and also in their Lipschitz seminorms, uniformly on $\Gamma\in BC^{1,1}$.
-- source:
--   Smoothness of Φ_k away from its pole on a BC^{1,1} curve; used for Theorem 6.1 (proof, step on differentiation in the source) of C. Wu and J. Yang, arXiv:2406.06129v2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- The incident data of a point source are differentiable in the source position, in the
Hölder norms, with derivative the data of the dipole `∇ₓΦ(x,z)·ν`. -/
theorem incData_point_diffquot (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (ν : R2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (z : R2) (hz : z ∈ Dplus f) :
    (∀ t : ℝ, t ≠ 0 → z - t • ν ∈ Dplus f →
      IsBC1AlphaGam f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s) ∧
      IsBC0AlphaGam f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).2 s -
        (incData f (pointSource k z)).2 s) - (incData f (dipoleSource k z ν)).2 s)) ∧
    Tendsto (fun t : ℝ => holderNorm1 f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s) +
      holderNorm0 f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).2 s -
        (incData f (pointSource k z)).2 s) - (incData f (dipoleSource k z ν)).2 s)) (𝓝[≠] 0) (𝓝 0) := by
  sorry

end RoughSurfaceScattering
