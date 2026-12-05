-- Prove2me | Theorems.hex_d0.hex_7e.Thm_RoughSurfaceScattering_impedance_kernel_bounds
-- name    : RoughSurfaceScattering.impedance_kernel_bounds
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T14:04:29.30632+00:00
-- url     : https://prove2.me/theorems/d07e3d2a-cfa5-55c5-941d-bfa39296bef8
-- title:
--   Decay of the impedance Green's function and its derivatives near a point of D+ (bounds (2.6))
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $a<\inf f$, $x_0\in D^+$, and $G=G_k^{+(I)}(\cdot,\cdot;a)$. There are $r>0$ with $\bar B_r(x_0)\subseteq D^+$ and $C$ such that for $|x-x_0|\le r$ and $y=(t,f(t))\in\Gamma$,
--   $$|G(x,y)|,\ |\partial_{n'(y)}G(x,y)|,\ |\nabla_xG(x,y)|,\ |\nabla_x\partial_{n'(y)}G(x,y)|\le C\,(1+|x_{0,1}-t|)^{-3/2}.$$
--   *Proof (paper).* These are the bounds (2.6) for $G^{+(I)}$ (from [42]): decay like $|x-y|^{-3/2}$ for $x,y$ in a bounded strip, and boundedness for $x$ at positive distance from $\Gamma$; on the ball, $1+|x_1-t|$ and $1+|x_{0,1}-t|$ are comparable.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, kernel bounds (2.6) for the impedance half-plane Green's function G^{±(I)} (from [42], Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Kernel bounds (2.6) (from [42]): for `x₀ ∈ D^+` there is a closed ball around `x₀` inside
`D^+` on which the impedance Green's function `G = G_k^{+(I)}(·,·;a)` (`a < inf f`), its normal
derivative `∂G/∂n'(y)` at `y ∈ Γ`, and the `x`-gradients of both decay like
`(1 + |x₀,₁ - y₁|)^{-3/2}` along `Γ`. -/
theorem impedance_kernel_bounds (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (ha : a < finf f) (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ,
      ∀ x ∈ Metric.closedBall x0 r, ∀ t : ℝ,
        ‖Gimp k a 1 x (gpt f t)‖ ≤ C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x‖ ≤ C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
