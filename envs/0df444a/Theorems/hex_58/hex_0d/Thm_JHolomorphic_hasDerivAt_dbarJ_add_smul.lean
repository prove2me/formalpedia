-- Prove2me | Theorems.hex_58.hex_0d.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul
-- name    : JHolomorphic.hasDerivAt_dbarJ_add_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:37:31.498245+00:00
-- url     : https://prove2.me/theorems/580d1835-6f68-57d6-9fd4-69fb5858cf26
-- title:
--   First variation of the nonlinear Cauchy-Riemann operator
-- statement:
--   Let $E$ be a real normed space, $J:E\to\mathrm{End}(E)$, and $u,\xi:\mathbb{C}\to E$. Write $\bar\partial_J u=\partial_s u+J(u)\,\partial_t u$ for $z=s+it$. If $u$ and $\xi$ are differentiable at $z$ and $J$ is differentiable at $u(z)$, then
--   $$\frac{d}{d\tau}\Big|_{\tau=0}\bar\partial_J(u+\tau\xi)(z)=\partial_s\xi(z)+J(u(z))\,\partial_t\xi(z)+\big(DJ(u(z))\,\xi(z)\big)\,\partial_t u(z),$$
--   and $\tau\mapsto\bar\partial_J(u+\tau\xi)(z)$ is differentiable at $0$ with this derivative.
--
--   Role: the explicit formula for the linearized Cauchy–Riemann operator $D_u$ in a vector-space target, used whenever a problem is phrased through the derivative in $\tau$ of $\bar\partial_J(u+\tau\xi)$.
--
--   **Formalization Note** $\bar\partial_J u(z)$ is `JHolomorphic.dbarJ J u z` $=$ `fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I)`; $\partial_s$, $\partial_t$ are `fderiv ℝ · z 1` and `fderiv ℝ · z Complex.I`; the conclusion is a `HasDerivAt` statement at $\tau=0$.
-- source:
--   D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS Colloquium Publications 52 (2012), § 3.1

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- The first variation of the nonlinear Cauchy–Riemann operator `u ↦ ∂ₛu + J(u) ∂ₜu`: at a point `z`
where `u` and `ξ` are differentiable and `J` is differentiable at `u z`, the derivative at `τ = 0` of
`τ ↦ ∂̄_J(u + τ ξ)(z)` is `∂ₛξ + J(u) ∂ₜξ + (DJ(u) ξ) ∂ₜu`. -/
theorem hasDerivAt_dbarJ_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ : ℂ → E) (z : ℂ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hJ : DifferentiableAt ℝ J (u z)) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • ξ) z)
      (fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ J (u z) (ξ z) (fderiv ℝ u z Complex.I)) 0 := by
  sorry

end JHolomorphic
