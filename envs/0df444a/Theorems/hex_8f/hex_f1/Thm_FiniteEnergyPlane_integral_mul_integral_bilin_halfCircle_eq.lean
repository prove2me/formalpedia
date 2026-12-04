-- Prove2me | Theorems.hex_8f.hex_f1.Thm_FiniteEnergyPlane_integral_mul_integral_bilin_halfCircle_eq
-- name    : FiniteEnergyPlane.integral_mul_integral_bilin_halfCircle_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T11:58:36.357721+00:00
-- url     : https://prove2.me/theorems/8ff16813-8566-541a-9d7b-eedce8d2cf9e
-- title:
--   Half-annulus identity for the pull-back of a constant 2-form
-- statement:
--   Let $F$ be a real Banach space, $\sigma$ an antisymmetric continuous bilinear form on $F$, $q\in F$ and $0<a\le b$. Let $u:\mathbb C\to F$ be of class $C^2$ on the open half-annulus $\{a<|z|<b,\ \operatorname{Im}z>0\}$, and let $Du$ be a field of real-linear maps $\mathbb C\to F$ that agrees with the derivative of $u$ there, where $u$ and $Du$ are continuous on the closed half-annulus $A=\{a\le|z|\le b,\ \operatorname{Im}z\ge0\}$. Write $z(r,\theta)=re^{i\theta}$. Then
--   $$\int_a^b r\int_0^\pi\sigma\big(Du\,1,\ Du\,i\big)\big(z(r,\theta)\big)\,d\theta\,dr
--   =\tfrac12\int_0^\pi\sigma\big(u-q,\ Du\,(z\,i)\big)\big(z(b,\theta)\big)\,d\theta-\tfrac12\int_0^\pi\sigma\big(u-q,\ Du\,(z\,i)\big)\big(z(a,\theta)\big)\,d\theta$$
--   $$\qquad+\tfrac12\int_a^b\Big(\sigma\big(u(-r)-q,\ Du(-r)\,1\big)+\sigma\big(u(r)-q,\ Du(r)\,1\big)\Big)\,dr .$$
--   In words: the integral of $u^*\sigma$ over the half-annulus equals the integral of $\tfrac12\sigma(u-q,du)$ over its boundary (outer arc, inner arc and the two segments on the real axis).
--
--   Role: the basic identity behind energy estimates for pseudoholomorphic half-disks near a boundary point, where $u$ is only known to be regular up to the real axis.
--
--   **Formalization Note** $Du$ is any `ℂ → ℂ →L[ℝ] F` with `fderiv ℝ u z = Du z` on the open half-annulus; $z(r,\theta)$ is `circleMap 0 r θ`, and $z\,i$ is `circleMap 0 r θ * Complex.I`. The real-axis points are `(r : ℂ)` and `-(r : ℂ)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32 (auxiliary statement)

import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped ContDiff Real

/-- Half-annulus identity for a constant 2-form. Let `σ` be an antisymmetric continuous bilinear
form on a Banach space `F`, `q ∈ F`, `0 < a ≤ b`, and let `u : ℂ → F` be of class `C²` on the open
half-annulus `{a < |z| < b, Im z > 0}`, with `u` and a field of linear maps `Du` continuous on the
closed half-annulus `{a ≤ |z| ≤ b, Im z ≥ 0}` and `Du = Du(u)` on the open half-annulus. Then
`∫_a^b r ∫_0^π σ(∂ₓu, ∂ᵧu)(r e^{iθ}) dθ dr` equals one half of the difference of the arc terms
`∫_0^π σ(u - q, ∂_θ u)` at radii `b` and `a`, plus one half of the boundary terms
`∫_a^b (σ(u(-r) - q, ∂ₓu(-r)) + σ(u(r) - q, ∂ₓu(r))) dr` on the real axis. -/
theorem integral_mul_integral_bilin_halfCircle_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ x y, σ x y = -σ y x)
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im})
    (hDu : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → 0 < z.im → fderiv ℝ u z = Du z)
    (huc : ContinuousOn u {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im})
    (hDc : ContinuousOn Du {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im}) (q : F) :
    ∫ r in a..b, r * ∫ θ in 0..π,
        σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) =
      (1 / 2) * (∫ θ in 0..π, σ (u (circleMap 0 b θ) - q)
          (Du (circleMap 0 b θ) (circleMap 0 b θ * Complex.I))) -
        (1 / 2) * (∫ θ in 0..π, σ (u (circleMap 0 a θ) - q)
          (Du (circleMap 0 a θ) (circleMap 0 a θ * Complex.I))) +
        (1 / 2) * ∫ r in a..b, (σ (u (-(r : ℂ)) - q) (Du (-(r : ℂ)) 1) +
          σ (u (r : ℂ) - q) (Du (r : ℂ) 1)) := by
  sorry

end FiniteEnergyPlane
