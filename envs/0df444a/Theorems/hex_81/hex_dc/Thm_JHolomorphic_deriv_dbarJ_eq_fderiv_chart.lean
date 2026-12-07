-- Prove2me | Theorems.hex_81.hex_dc.Thm_JHolomorphic_deriv_dbarJ_eq_fderiv_chart
-- name    : JHolomorphic.deriv_dbarJ_eq_fderiv_chart
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:50:03.388562+00:00
-- url     : https://prove2.me/theorems/81dc17bd-0795-59a2-ac5d-fa4d83e201bd
-- title:
--   The linearized Cauchy-Riemann operator at the zero section of a chart
-- statement:
--   Let $E$ be a real normed space, $r>0$ and $u_0:\mathbb{C}\to E$. Let $\Phi:\mathbb{C}\times E\to E$ be smooth on $\bar D\times B_r(0)$, where $\bar D$ is the closed unit disk, and for an operator field $J:E\to\operatorname{End}_{\mathbb{R}}(E)$ let
--   $$f_J(z,(v,P))=D\Phi(z,v)(1,P1)+J(\Phi(z,v))\,D\Phi(z,v)(i,Pi),\qquad (v,P)\in E\times\operatorname{Hom}_{\mathbb{R}}(\mathbb{C},E),$$
--   so that $\partial_su+J(u)\partial_tu=f_J(z,(\xi(z),D\xi(z)))$ for $u(z)=\Phi(z,\xi(z))$ at interior points. Assume $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$ for $z\in\bar D$. Let $z$ lie in the open unit disk, assume $J$ is differentiable at $u_0(z)$ and $\eta:\mathbb{C}\to E$ is differentiable at $z$. Then
--   $$\frac{d}{d\tau}\Big|_{\tau=0}\big(\partial_s+J(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)=D_x f_J(z,0)\,\big(\eta(z),D\eta(z)\big),$$
--   where $D_xf_J(z,0)$ is the derivative of $x\mapsto f_J(z,x)$ at $x=0$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates` (estimates for the Cauchy–Riemann operator of $\tilde J$ in a chart around an embedded holomorphic disk); it identifies the linearized operator $L$ with the derivative of the chart expression of the Cauchy–Riemann operator.
--
--   **Formalization Note**: $u\mapsto\partial_su+J(u)\partial_tu$ is `JHolomorphic.dbarJ J`, $D_v\Phi(z,0)$ is `fderiv ℝ (fun v => Φ (z, v)) 0`, smoothness is `ContDiffOn ℝ ∞ Φ (closedBall 0 1 ×ˢ ball 0 r)`, and $f_J$ is a map `f : ℂ × (E × (ℂ →L[ℝ] E)) → E` given by the displayed formula (hypothesis `hf`). The left side is `deriv (fun τ : ℝ => dbarJ J (u₀ + τ • η) z) 0` and the right side is `fderiv ℝ (fun x => f (z, x)) 0 (η z, fderiv ℝ η z)`.
-- source:
--   Standard; cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, Section 3.1 and Appendix B

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- The first variation of `∂̄_J` at `u₀` in a chart. Let `Φ : ℂ × E → E` be smooth on
`D̄ × B(0, r)` with `Φ (z, 0) = u₀ z` and `D_v Φ (z, 0) = id` for `z ∈ D̄`, and let
`f (z, (v, P)) = DΦ(z, v)(1, P 1) + J(Φ(z, v)) DΦ(z, v)(i, P i)` (so that
`∂̄_J (w ↦ Φ (w, ξ w)) z = f (z, (ξ z, Dξ z))`). At a point `z` of the open disk where `J` is
differentiable at `u₀ z` and `η` is differentiable, `d/dτ|₀ ∂̄_J(u₀ + τ η)(z)` equals the partial derivative
of `f (z, ·)` at `0` applied to `(η z, Dη z)`. -/
theorem deriv_dbarJ_eq_fderiv_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u₀ : ℂ → E) (r : ℝ) (hr : 0 < r) (Φ : ℂ × E → E)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ E)
    (f : ℂ × (E × (ℂ →L[ℝ] E)) → E)
    (hf : ∀ x, f x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I)))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hJ : DifferentiableAt ℝ J (u₀ z)) (η : ℂ → E)
    (hη : DifferentiableAt ℝ η z) :
    deriv (fun τ : ℝ => dbarJ J (u₀ + τ • η) z) 0 =
      fderiv ℝ (fun x => f (z, x)) 0 (η z, fderiv ℝ η z) := by
  sorry

end JHolomorphic
