-- Prove2me | Theorems.hex_c4.hex_fb.Thm_RoughSurfaceScattering_laplace_double_layer_abs_bound
-- name    : RoughSurfaceScattering.laplace_double_layer_abs_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T14:16:18.806317+00:00
-- url     : https://prove2.me/theorems/c4fbf387-7f1f-5c9e-a3a6-a59f3b5214a5
-- title:
--   Uniform bound for the modulus of the Laplace double-layer kernel
-- statement:
--   Let $D_0\subseteq\mathbb R^2$ be a bounded $C^{2,\lambda}$ domain with outward unit normal $\nu$, and $\Phi_0(x,y)=\frac1{2\pi}\log\frac1{|x-y|}$. There is $K$ such that for every $x\in D_0$ the function $y\mapsto|\partial\Phi_0(x,y)/\partial\nu(y)|$ is integrable on $\partial D_0$ with respect to arc length, and
--   $$\int_{\partial D_0}\Big|\frac{\partial\Phi_0(x,y)}{\partial\nu(y)}\Big|\,ds(y)\le K .$$
--   *Proof (classical).* For a $C^2$ boundary, $|(x-y)\cdot\nu(y)|\le c|x-y|^2$ for $x,y\in\partial D_0$, so the double-layer kernel is bounded on $\partial D_0\times\partial D_0$. For $x$ near the boundary, comparison with the nearest boundary point and the Gauss integral $\int_{\partial D_0}\partial_{\nu(y)}\Phi_0(x,y)\,ds(y)=-1$ give the uniform bound (Colton–Kress, Kress Ch. 6).
-- source:
--   D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory (4th ed.), Section 3.1, and R. Kress, Linear Integral Equations, Chapter 6 (the double-layer kernel on a C^2 boundary is continuous and the integral of its modulus is uniformly bounded); used in arXiv:2406.06129v2, proof of Theorem 5.3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Classical potential theory (Colton–Kress): on the boundary of a bounded `C^{2,λ}` domain the
absolute double-layer kernel `|∂Φ₀(x,y)/∂n(y)|` is integrable in `y` with respect to arc length,
with integral bounded uniformly in `x ∈ D₀`. -/
theorem laplace_double_layer_abs_bound (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (D0 : Set R2) (hD0 : IsC2LambdaDomain lam D0) :
    ∃ K : ℝ, ∀ x ∈ D0,
      Integrable (fun y => ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖)
        ((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)) ∧
      ∫ y, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖
        ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)) ≤ K := by
  sorry

end RoughSurfaceScattering
