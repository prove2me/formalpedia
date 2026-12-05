-- Prove2me | Theorems.hex_b0.hex_c1.Thm_FiniteEnergyPlane_fderiv_mul_eq_det_smul_of_im_conj_eq
-- name    : FiniteEnergyPlane.fderiv_mul_eq_det_smul_of_im_conj_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:30:47.924698+00:00
-- url     : https://prove2.me/theorems/b0c12d4a-b649-55d7-923f-476009abf7c4
-- title:
--   A planar vector field becomes radial in an inverting chart
-- statement:
--   Let $\psi,\varphi:\mathbb{C}\to\mathbb{C}$ be $C^1$, $r,c\in\mathbb{R}$, and $Y:\mathbb{C}\to\mathbb{C}$. Assume that for every $\zeta$ in the disk $B(0,r)$:
--   * $\psi(\varphi(\zeta))=\zeta$ and $\det D\psi(\varphi(\zeta))>0$;
--   * $\operatorname{Im}\big(\overline{Y(\varphi\zeta)}\,v\big)=c\,\operatorname{Im}\big(\overline{\psi(\varphi\zeta)}\,D\psi(\varphi\zeta)v\big)$ for all $v\in\mathbb{C}$.
--
--   Then for every $\zeta\in B(0,r)$
--   $$\det D\varphi(\zeta)>0\qquad\text{and}\qquad D\varphi(\zeta)(c\,\zeta)=\det D\varphi(\zeta)\;Y(\varphi(\zeta)).$$
--
--   So in the chart $\varphi$ (a local inverse of $\psi$) the field $Y$, divided by the Jacobian of the chart, is the radial field $\zeta\mapsto c\zeta$. This is the form in which characteristic fields of disks are read off in charts.
--
--   **Formalization Note** `c ζ` is the complex product `(c : ℂ) * ζ`; the Jacobian is `LinearMap.det` of `fderiv ℝ φ ζ`, acting on `Y (φ ζ)` by real scalar multiplication.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Mathlib

namespace FiniteEnergyPlane

open Metric

/-- A vector field in a chart inverting `ψ`. Let `ψ, φ : ℂ → ℂ` be `C¹` with `ψ (φ ζ) = ζ` on
`ball 0 r`, `det Dψ > 0` at the points `φ ζ`, and let `Y : ℂ → ℂ` and `c : ℝ` satisfy
`Im(conj (Y (φ ζ)) · v) = c · Im(conj (ψ (φ ζ)) · Dψ(φ ζ) v)` for all `v` and `ζ ∈ ball 0 r`. Then on
`ball 0 r` the Jacobian of `φ` is positive and `Dφ(ζ)(c ζ) = det Dφ(ζ) · Y (φ ζ)`. -/
theorem fderiv_mul_eq_det_smul_of_im_conj_eq (Y ψ φ : ℂ → ℂ) (c r : ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hφ : ContDiff ℝ 1 φ) (hinv : ∀ ζ ∈ ball (0 : ℂ) r, ψ (φ ζ) = ζ)
    (hdet : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ ψ (φ ζ) : ℂ →ₗ[ℝ] ℂ))
    (h : ∀ ζ ∈ ball (0 : ℂ) r, ∀ v : ℂ, (starRingEnd ℂ (Y (φ ζ)) * v).im =
      c * (starRingEnd ℂ (ψ (φ ζ)) * fderiv ℝ ψ (φ ζ) v).im) :
    ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) ∧
      fderiv ℝ φ ζ ((c : ℂ) * ζ) = LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • Y (φ ζ) := by
  sorry

end FiniteEnergyPlane
