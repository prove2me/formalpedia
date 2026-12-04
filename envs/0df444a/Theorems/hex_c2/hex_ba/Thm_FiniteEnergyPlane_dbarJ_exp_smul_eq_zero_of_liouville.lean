-- Prove2me | Theorems.hex_c2.hex_ba.Thm_FiniteEnergyPlane_dbarJ_exp_smul_eq_zero_of_liouville
-- name    : FiniteEnergyPlane.dbarJ_exp_smul_eq_zero_of_liouville
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:36:04.456386+00:00
-- url     : https://prove2.me/theorems/c2babe14-ef57-5808-8a18-8a753a9d22f1
-- title:
--   The Cauchy–Riemann equations of the symplectization structure in (a, w)-coordinates, converse
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact form $\lambda=\lambda_0|_S$, Reeb field $R$ and contact planes $\xi$, let $\pi_\xi v=v-\lambda(v)R$ be the projection onto $\xi$ along $R$, and let $\tilde J$ be the symplectization structure on $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$ determined by a compatible complex structure $J$ on $\xi$. Let $w:\mathbb{C}\to\mathbb{R}^{2n+2}$ take values in $S$ near a point $z$, and let $a:\mathbb{C}\to\mathbb{R}$; suppose both are differentiable at $z$ and that at $z$
--   $$a_s=\lambda_w(w_t),\qquad a_t=-\lambda_w(w_s),\qquad J(w)\,\pi_\xi w_s=\pi_\xi w_t .$$
--   Then $u=e^{2a}w$ satisfies the Cauchy–Riemann equation $\bar\partial_{\tilde J}u(z)=u_s+\tilde J(u)\,u_t=0$ at $z$.
--
--   This is the converse of the pointwise $(a,w)$-form of the Cauchy–Riemann equations of $\tilde J$: it lets one write down $\tilde J$-holomorphic maps by prescribing their $\mathbb{R}$-coordinate and their projection to $S$.
--
--   **Formalization Note** The level is `IsStrictlyStarShapedLevel H` in `V n`; $J$ is `IsCompatibleXiStructure H J`, $\tilde J$ is `Jtilde H J`, $\lambda_w(v)$ is `liouville (w z) v`, $\pi_\xi$ is `piXi H (w z)`, $\partial_s,\partial_t$ are `ds`, `dt`, and the Cauchy–Riemann operator is `JHolomorphic.dbarJ`, as in `FiniteEnergyPlane_Setting` and `FiniteEnergyPlane_Winding`. "Near $z$" is `∀ᶠ z' in 𝓝 z`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Filter Topology

/-- The Cauchy–Riemann equations of `J̃` in the coordinates `(a, w)`, at a single point, read
backwards. Let `w : ℂ → V n` take values in `S` near `z`, let `a : ℂ → ℝ`, both differentiable at
`z`, and suppose `∂ₛa = λ_w(∂ₜw)`, `∂ₜa = -λ_w(∂ₛw)` and `J(w) π_ξ ∂ₛw = π_ξ ∂ₜw` at `z`. Then
`u = e^{2a} w` satisfies `∂̄_{J̃} u (z) = 0`. -/
theorem dbarJ_exp_smul_eq_zero_of_liouville {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (a : ℂ → ℝ) (w : ℂ → V n) (z : ℂ)
    (ha : DifferentiableAt ℝ a z) (hw : DifferentiableAt ℝ w z)
    (hwS : ∀ᶠ z' in 𝓝 z, w z' ∈ energySurface H)
    (hs : ds a z = liouville (w z) (dt w z)) (ht : dt a z = -liouville (w z) (ds w z))
    (hJw : J (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z)) :
    JHolomorphic.dbarJ (Jtilde H J) (fun z => Real.exp (2 * a z) • w z) z = 0 := by
  sorry

end FiniteEnergyPlane
