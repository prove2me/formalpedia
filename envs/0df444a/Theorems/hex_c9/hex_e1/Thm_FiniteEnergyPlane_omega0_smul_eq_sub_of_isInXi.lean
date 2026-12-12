-- Prove2me | Theorems.hex_c9.hex_e1.Thm_FiniteEnergyPlane_omega0_smul_eq_sub_of_isInXi
-- name    : FiniteEnergyPlane.omega0_smul_eq_sub_of_isInXi
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T11:20:14.181928+00:00
-- url     : https://prove2.me/theorems/c9e168ad-32c7-5241-956b-3a7e6fce5594
-- title:
--   Three vectors in a contact plane of a star-shaped level in R^4 satisfy the planar omega identity
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $x\in S$, and $\xi_x=\ker\lambda_0(x)\cap\ker dH(x)$ the contact plane at $x$. Then for all $u,v,w\in\xi_x$,
--   $$\omega_0(u,w)\,v=\omega_0(v,w)\,u-\omega_0(v,u)\,w .$$
--
--   The identity expresses that $\xi_x$ is a two-dimensional symplectic plane: whenever $\omega_0(u,w)\ne0$, it writes any $v\in\xi_x$ explicitly in the basis $u,w$. It is used to reduce linear-algebra statements on $\xi$ to a pair of vectors.
--
--   **Formalization Note.** `V 1 = Fin 4 → ℝ`; `IsInXi H x v` means `liouville x v = 0 ∧ fderiv ℝ H x v = 0`; `omega0` is the standard symplectic form, all from `Definitions.Def_FiniteEnergyPlane_Setting`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (parameter families of almost complex structures)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The contact plane `ξ_x` of a strictly star-shaped level in `ℝ⁴` is a symplectic plane: any three
vectors `u, v, w ∈ ξ_x` satisfy `ω₀(u, w) v = ω₀(v, w) u - ω₀(v, u) w`. -/
theorem omega0_smul_eq_sub_of_isInXi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) {u v w : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v)
    (hw : IsInXi H x w) :
    omega0 u w • v = omega0 v w • u - omega0 v u • w := by
  sorry

end FiniteEnergyPlane
