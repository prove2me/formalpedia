-- Prove2me | Theorems.hex_b7.hex_a4.Thm_FiniteEnergyPlane_fderiv_eq_smul_id_of_im_conj_eq
-- name    : FiniteEnergyPlane.fderiv_eq_smul_id_of_im_conj_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:29:18.404023+00:00
-- url     : https://prove2.me/theorems/b7a456db-6a56-57ee-a2d4-50009d2cb104
-- title:
--   Linearization of a vector field from a planar area identity
-- statement:
--   Let $Y,\psi:\mathbb{C}\to\mathbb{C}$, $z_0\in\mathbb{C}$ and $c\in\mathbb{R}$, where $Y$ is differentiable at $z_0$, $\psi$ is of class $C^1$ and $\psi(z_0)=0$. Suppose that for all $z$ in a neighbourhood of $z_0$ and all $v\in\mathbb{C}$
--   $$\operatorname{Im}\big(\overline{Y(z)}\,v\big)=c\,\operatorname{Im}\big(\overline{\psi(z)}\,D\psi(z)v\big).$$
--   Then
--   $$DY(z_0)=c\,\det D\psi(z_0)\cdot\mathrm{id}_{\mathbb{C}} .$$
--
--   In the language of forms: if the dual 1-form $\iota_Y(ds\wedge dt)$ of $Y$ equals $c$ times the pull-back by $\psi$ of $s\,dt-t\,ds$ near a point that $\psi$ sends to $0$, then the linearization of $Y$ at that point is a real multiple of the identity.
--
--   **Formalization Note** The identity map is `ContinuousLinearMap.id ℝ ℂ`, multiplied by the real scalar; complex conjugation is `starRingEnd ℂ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Linearization from an area identity. Let `Y, ψ : ℂ → ℂ` with `Y` differentiable at `z₀`, `ψ`
of class `C¹` and `ψ z₀ = 0`, and `c : ℝ`. If near `z₀` the field `Y` satisfies
`Im(conj (Y z) · v) = c · Im(conj (ψ z) · Dψ(z) v)` for all `v`, then the derivative of `Y` at `z₀`
is the multiple `c · det Dψ(z₀)` of the identity. -/
theorem fderiv_eq_smul_id_of_im_conj_eq (Y ψ : ℂ → ℂ) (z₀ : ℂ) (c : ℝ)
    (hY : DifferentiableAt ℝ Y z₀) (hψ : ContDiff ℝ 1 ψ) (hψ0 : ψ z₀ = 0)
    (h : ∀ᶠ z in 𝓝 z₀, ∀ v : ℂ, (starRingEnd ℂ (Y z) * v).im =
      c * (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im) :
    fderiv ℝ Y z₀ = (c * LinearMap.det (fderiv ℝ ψ z₀ : ℂ →ₗ[ℝ] ℂ)) • ContinuousLinearMap.id ℝ ℂ := by
  sorry

end FiniteEnergyPlane
