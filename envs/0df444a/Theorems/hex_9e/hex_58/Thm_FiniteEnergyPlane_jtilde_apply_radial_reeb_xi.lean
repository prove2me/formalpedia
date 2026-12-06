-- Prove2me | Theorems.hex_9e.hex_58.Thm_FiniteEnergyPlane_jtilde_apply_radial_reeb_xi
-- name    : FiniteEnergyPlane.jtilde_apply_radial_reeb_xi
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T16:58:49.400844+00:00
-- url     : https://prove2.me/theorems/9e5831bb-772a-55fe-9ca8-a6a46e2a82d1
-- title:
--   Values of the symplectization almost complex structure on the radial, Reeb and contact directions
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi_x=\ker\lambda_0(x)\cap\ker dH(x)$, let $J$ be any family of real-linear maps of $\mathbb{R}^4$, and let $\tilde J$ be the almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$ built from $J$. For $y\neq0$ let $r>0$ be the scalar with $ry\in S$ and $x=ry$. Then
--   $$\tilde J(y)(2y)=r^{-1}R(x),\qquad \tilde J(y)\big(r^{-1}R(x)\big)=-2y,\qquad \tilde J(y)v=J(x)v\quad(v\in\xi_x).$$
--
--   Role: the values of $\tilde J$ on the radial vector $\partial_a=2y$, the lifted Reeb vector and the contact plane; they identify $(\partial_a,R)$ and $\xi$ as $\tilde J$-complex lines and are used to build complex frames of the symplectization.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, $r$ is `scaleToS H y`, $x$ is `proj H y`, $R$ is `reeb H`, and $v\in\xi_x$ is `IsInXi H (proj H y) v`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515-563, Section 1; U. Hryniewicz, J. Symplectic Geom. 12 (2014), Section 2.2

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The values of `J̃` on the symplectization frame. For `y ≠ 0`, with `x = proj H y` and
`r = scaleToS H y`, `J̃(y)` maps the radial vector `∂ₐ = 2y` to the lifted Reeb vector
`r⁻¹ R(x)`, maps `r⁻¹ R(x)` to `-2y`, and agrees with `J(x)` on `ξ_x`. -/
theorem jtilde_apply_radial_reeb_xi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0) :
    Jtilde H J y ((2 : ℝ) • y) = (scaleToS H y)⁻¹ • reeb H (proj H y) ∧
      Jtilde H J y ((scaleToS H y)⁻¹ • reeb H (proj H y)) = -((2 : ℝ) • y) ∧
      ∀ v : V 1, IsInXi H (proj H y) v → Jtilde H J y v = J (proj H y) v := by
  sorry

end FiniteEnergyPlane
