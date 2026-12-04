-- Prove2me | Theorems.hex_c1.hex_64.Thm_FiniteEnergyPlane_setIntegral_mul_bilin_fderiv_eq_of_sphere
-- name    : FiniteEnergyPlane.setIntegral_mul_bilin_fderiv_eq_of_sphere
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T15:24:10.055993+00:00
-- url     : https://prove2.me/theorems/c164f3fd-8cd2-57d1-b890-783afdf93dd4
-- title:
--   Integration by parts for an antisymmetric form on the unit disk with vanishing boundary term
-- statement:
--   Let $F$ be a real normed space and $\sigma$ a bounded bilinear form on $F$ with $\sigma(v,w)=-\sigma(w,v)$. Let $U\subset\mathbb{C}$ be open, $D$ the closed unit disk and $\mathring D$ the open one. Let $u$ be $C^2$ on $U\cap D$, let $\psi$ be a real $C^1$ function on $U\cap D$ that vanishes on $D$ outside a compact set $C\subset U$, and let $q\in F$. Assume that at every $z\in U\cap\partial D$
--   $$\sigma\big(u(z)-q,\ \partial_\theta u(z)\big)=0,\qquad \partial_\theta u(z)=Du(z)(iz),$$
--   where $Du(z)$ is the derivative of $u$ within $U\cap D$. Then, writing $s+it$ for the coordinate of $\mathbb{C}$,
--   $$\int_{\mathring D}\psi\,\sigma(\partial_s u,\partial_t u)=-\frac12\int_{\mathring D}\Big(\partial_s\psi\,\sigma(u-q,\partial_t u)-\partial_t\psi\,\sigma(u-q,\partial_s u)\Big).$$
--
--   Role: the integration-by-parts identity behind monotonicity and energy estimates for pseudoholomorphic disks whose boundary lies on a totally real submanifold; the boundary counterpart of `FiniteEnergyPlane.integral_mul_bilin_fderiv_eq`.
--
--   **Formalization Note** $C^2$ and $C^1$ on $U\cap D$ are `ContDiffOn ℝ 2 u (U ∩ closedBall 0 1)` and `ContDiffOn ℝ 1 ψ (U ∩ closedBall 0 1)`; the boundary condition uses `fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)`. The vanishing of $\psi$ is stated as `∀ z ∈ closedBall 0 1, z ∉ C → ψ z = 0` with `C` compact and `C ⊆ U`. The integrals are over `ball 0 1` and use `fderiv`; $\partial_s,\partial_t$ are the derivatives in the directions $1$ and $i$.
-- source:
--   Standard (Stokes' theorem on the disk); boundary version of FiniteEnergyPlane.integral_mul_bilin_fderiv_eq

import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- Integration by parts for a constant antisymmetric form on the unit disk with a boundary term that
vanishes. Let `σ` be an antisymmetric bounded bilinear form on a real Banach space `F`, `U ⊆ ℂ` open,
`u` a `C²` map on `U ∩ D` (`D` the closed unit disk), `ψ` a real `C¹` function on `U ∩ D` that
vanishes on `D` outside a compact subset of `U`, and `q ∈ F`, such that
`σ(u z - q, ∂_θ u(z)) = 0` at every `z ∈ U ∩ ∂D`, where `∂_θ u(z) = Du(z)(i z)` is the derivative of `u`
within `U ∩ D` along the circle. Then, with `s + i t` the coordinate of `ℂ`,
`∫_{D°} ψ σ(∂ₛu, ∂ₜu) = -½ ∫_{D°} (∂ₛψ σ(u - q, ∂ₜu) - ∂ₜψ σ(u - q, ∂ₛu))`. -/
theorem setIntegral_mul_bilin_fderiv_eq_of_sphere {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ v w, σ v w = -σ w v) {U : Set ℂ}
    (hU : IsOpen U) {u : ℂ → F} (hu : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1)) {ψ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (U ∩ closedBall 0 1)) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U)
    (hψC : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → ψ z = 0) (q : F)
    (hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1,
      σ (u z - q) (fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)) = 0) :
    ∫ z in ball (0 : ℂ) 1, ψ z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) =
      -(1 / 2) * ∫ z in ball (0 : ℂ) 1, (fderiv ℝ ψ z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ ψ z Complex.I * σ (u z - q) (fderiv ℝ u z 1)) := by
  sorry

end FiniteEnergyPlane
