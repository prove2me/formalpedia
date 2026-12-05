-- Prove2me | Theorems.hex_92.hex_16.Thm_FiniteEnergyPlane_exists_contDiff_fderiv_eq_im_conj_sub
-- name    : FiniteEnergyPlane.exists_contDiff_fderiv_eq_im_conj_sub
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:23.564772+00:00
-- url     : https://prove2.me/theorems/9216b726-7dd5-5ede-975a-4527bb3a280c
-- title:
--   A primitive of a closed 1-form built from two planar maps
-- statement:
--   Write $\langle u,v\rangle_\omega=\operatorname{Im}(\bar u\,v)$ for the standard area form on $\mathbb{C}=\mathbb{R}^2$. Let $\psi,X:\mathbb{C}\to\mathbb{C}$ be smooth maps with
--   $$\det D\psi(z)=\operatorname{tr} DX(z)\qquad\text{for every } z .$$
--   Then there is a smooth $g:\mathbb{C}\to\mathbb{R}$ such that for all $z,v\in\mathbb{C}$
--   $$Dg(z)\,v=\tfrac12\operatorname{Im}\big(\overline{\psi(z)}\,D\psi(z)v\big)-\operatorname{Im}\big(\overline{X(z)}\,v\big).$$
--
--   In the language of forms: with $\beta_0=\tfrac12(s\,dt-t\,ds)$ and $\alpha_X=\iota_X(ds\wedge dt)$, the 1-form $\psi^*\beta_0-\alpha_X$ is exact on the whole plane. It is used to correct the dual 1-form of a planar vector field by an exact form so that it becomes $\beta_0$ in the coordinates given by $\psi$.
--
--   **Formalization Note** The 1-form is written out pointwise with `starRingEnd ℂ` (complex conjugation) and `Complex.im`; determinant and trace are `LinearMap.det` and `LinearMap.trace ℝ ℂ` of the real derivatives.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A global primitive on the plane. Let `ψ, X : ℂ → ℂ` be smooth with
`det Dψ(z) = tr DX(z)` at every point. Then there is a smooth `g : ℂ → ℝ` with
`Dg(z) v = Im(conj (ψ z) · Dψ(z) v) / 2 - Im(conj (X z) · v)` for all `z` and `v`, i.e. `g` is a
primitive of the 1-form `ψ*((s dt - t ds)/2) - ι_X (ds ∧ dt)`. -/
theorem exists_contDiff_fderiv_eq_im_conj_sub (ψ X : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hX : ContDiff ℝ ∞ X)
    (h : ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z v, fderiv ℝ g z v =
      (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im / 2 - (starRingEnd ℂ (X z) * v).im := by
  sorry

end FiniteEnergyPlane
