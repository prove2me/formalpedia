-- Prove2me | Theorems.hex_ab.hex_d0.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul_fderiv
-- name    : JHolomorphic.hasDerivAt_dbarJ_add_smul_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:37:31.428879+00:00
-- url     : https://prove2.me/theorems/abd03792-b87f-5060-84a8-65d073748409
-- title:
--   The linearized Cauchy-Riemann operator on infinitesimal reparametrizations
-- statement:
--   Let $E$ be a real normed space, $J:E\to\mathrm{End}(E)$, $U\subset\mathbb{C}$ open, and $u:\mathbb{C}\to E$ of class $C^2$ on $U$ and $J$-holomorphic there ($\partial_su+J(u)\partial_tu=0$ on $U$), with $J$ differentiable at the points $u(z)$, $z\in U$, and $J(u(z))^2=-1$. Let $v:\mathbb{C}\to\mathbb{C}$ be differentiable on $U$ and $\xi(w)=Du(w)\,v(w)$. Then for $z\in U$
--   $$\frac{d}{d\tau}\Big|_{\tau=0}\bar\partial_J(u+\tau\xi)(z)=Du(z)\big(\partial_sv(z)+i\,\partial_tv(z)\big).$$
--
--   Role: the linearization of $\bar\partial_J$ at a $J$-holomorphic map, restricted to vector fields tangent to the map, is the standard $\bar\partial$ operator on the domain; this identifies the tangential block of the linearized operator.
--
--   **Formalization Note** $\bar\partial_J$ is `JHolomorphic.dbarJ J`, $Du(w)\,v(w)$ is `fderiv ℝ u w (v w)`, and the variation is `u + τ • fun w => fderiv ℝ u w (v w)`; $C^2$ on $U$ is `ContDiffOn ℝ 2 u U`, $J(u(z))^2=-1$ is `(J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E`, and the conclusion is a `HasDerivAt` statement at $\tau=0$.
-- source:
--   D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS Colloquium Publications 52 (2012), § 3.1

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- Variations of a `J`-holomorphic map along its own reparametrizations. Let `u` be `C²` and
`J`-holomorphic on an open set `U`, with `J` differentiable and `J² = -1` along `u(U)`, and let `v` be a
complex-valued function differentiable on `U`. Then the first variation at `τ = 0` of
`τ ↦ ∂̄_J(u + τ ξ)(z)`, `ξ(w) = Du(w) v(w)`, is `Du(z) (∂ₛv + i ∂ₜv)(z)`. -/
theorem hasDerivAt_dbarJ_add_smul_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E) (hu : ContDiffOn ℝ 2 u U)
    (hJ : ∀ z ∈ U, DifferentiableAt ℝ J (u z))
    (hJJ : ∀ z ∈ U, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : IsJHolomorphicOn J U u) (v : ℂ → ℂ) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • fun w => fderiv ℝ u w (v w)) z)
      (fderiv ℝ u z (fderiv ℝ v z 1 + Complex.I * fderiv ℝ v z Complex.I)) 0 := by
  sorry

end JHolomorphic
