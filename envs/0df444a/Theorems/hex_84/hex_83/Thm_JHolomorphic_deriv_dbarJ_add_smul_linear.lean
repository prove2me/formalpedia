-- Prove2me | Theorems.hex_84.hex_83.Thm_JHolomorphic_deriv_dbarJ_add_smul_linear
-- name    : JHolomorphic.deriv_dbarJ_add_smul_linear
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:41:52.574842+00:00
-- url     : https://prove2.me/theorems/8483f495-cdf8-5f8a-b793-81f300e74fc9
-- title:
--   Linearity of the first variation of the nonlinear Cauchy-Riemann operator
-- statement:
--   Let $E$ be a real normed space, $J:E\to\mathcal{L}(E)$ and $u,\xi,\eta:\mathbb{C}\to E$, and write $\bar\partial_J u=\partial_s u+J(u)\partial_t u$ ($z=s+it$). Let $z\in\mathbb{C}$ be a point where $u,\xi,\eta$ are differentiable and $J$ is differentiable at $u(z)$, and put $L\zeta(z)=\frac{d}{d\tau}\big|_{\tau=0}\bar\partial_J(u+\tau\zeta)(z)$. Then for all $a,b\in\mathbb{R}$
--   $$L(a\xi+b\eta)(z)=a\,L\xi(z)+b\,L\eta(z).$$
--
--   Role: linearity of the linearized Cauchy–Riemann operator, used when solutions of linearized equations are combined or rescaled.
--
--   **Formalization Note** $\bar\partial_J$ is `JHolomorphic.dbarJ J`, and $L\zeta(z)$ is `deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u + τ • ζ) z) 0`.
-- source:
--   Standard; cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, Section 3.1

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology

/-- Linearity of the first variation of the nonlinear Cauchy–Riemann operator
`u ↦ ∂ₛu + J(u) ∂ₜu`: at a point `z` where `u`, `ξ`, `η` are differentiable and `J` is differentiable at
`u z`, the derivative at `τ = 0` of `τ ↦ ∂̄_J(u + τ (a ξ + b η))(z)` is `a` times that for `ξ` plus `b`
times that for `η`. -/
theorem deriv_dbarJ_add_smul_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ η : ℂ → E) (z : ℂ) (a b : ℝ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) (hJ : DifferentiableAt ℝ J (u z)) :
    deriv (fun τ : ℝ => dbarJ J (u + τ • (a • ξ + b • η)) z) 0 =
      a • deriv (fun τ : ℝ => dbarJ J (u + τ • ξ) z) 0 +
        b • deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 := by
  sorry

end JHolomorphic
