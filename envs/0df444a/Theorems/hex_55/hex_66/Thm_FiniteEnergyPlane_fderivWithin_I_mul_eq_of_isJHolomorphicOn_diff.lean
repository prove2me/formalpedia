-- Prove2me | Theorems.hex_55.hex_66.Thm_FiniteEnergyPlane_fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff
-- name    : FiniteEnergyPlane.fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:43:15.496488+00:00
-- url     : https://prove2.me/theorems/5566eebf-676e-5ff7-a166-88da6dab62ea
-- title:
--   Complex linearity of the derivative of a punctured J-holomorphic disk up to the boundary
-- statement:
--   Let $\Gamma\subset\mathbb C$ be finite, $\bar D$ the closed and $D$ the open unit disk, $E$ a real normed space and $J:E\to\operatorname{End}(E)$. Let $u$ be $C^1$ on $\bar D\setminus\Gamma$ and $J$-holomorphic on $D\setminus\Gamma$, and assume that at every $z\in\bar D\setminus\Gamma$ the field $J$ is continuous at $u(z)$ and $J(u(z))^2=-1$. Then for all $z\in\bar D\setminus\Gamma$ and $\nu\in\mathbb C$
--   $$Du(z)(i\nu)=J(u(z))\,Du(z)\nu .$$
--
--   Role: gives the Cauchy–Riemann equation at boundary points of a punctured disk, where it is not part of the definition. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $Du(z)$ is `fderivWithin ℝ u (closedBall 0 1) z`; $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn`. The set $\Gamma$ may meet the boundary circle.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `Γ` be a finite set and `u` a map of class `C¹` on the closed unit disk minus `Γ`,
`J`-holomorphic on the open disk minus `Γ`, where `J` is continuous along `u` and squares to `-1`
there. Then the derivative of `u` within the closed disk is complex linear for `J(u z)` at every point
of the closed disk minus `Γ`, boundary included. -/
theorem fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (Γ : Finset ℂ) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1 \ (Γ : Set ℂ)))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ),
      (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ (Γ : Set ℂ)) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) := by
  sorry

end FiniteEnergyPlane
