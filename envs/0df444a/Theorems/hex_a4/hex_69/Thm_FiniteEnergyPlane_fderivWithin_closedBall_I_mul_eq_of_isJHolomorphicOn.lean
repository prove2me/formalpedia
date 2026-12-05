-- Prove2me | Theorems.hex_a4.hex_69.Thm_FiniteEnergyPlane_fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn
-- name    : FiniteEnergyPlane.fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T11:47:18.302382+00:00
-- url     : https://prove2.me/theorems/a469f8a3-25cb-5ddd-97fd-ae7ca8b446c0
-- title:
--   Complex linearity of the derivative of a pseudoholomorphic disk up to the boundary
-- statement:
--   Let $E$ be a real normed space, $J:E\to\mathrm{End}_{\mathbb{R}}(E)$, and $u:\mathbb{C}\to E$ of class $C^1$ on the closed unit disk $\bar D$ and $J$-holomorphic on the open unit disk $D$, i.e. $\partial_su+J(u)\,\partial_tu=0$ on $D$. Assume that $J$ is continuous at $u(z)$ and $J(u(z))^2=-1$ for every $z\in\bar D$. Then for every $z\in\bar D$, boundary points included, and every $\nu\in\mathbb{C}$,
--   $$Du(z)(i\nu)=J(u(z))\,Du(z)\nu,$$
--   where $Du$ is the derivative of $u$ within $\bar D$.
--
--   Role: the tangent map of a pseudoholomorphic disk is complex linear on the whole closed disk, so its tangent planes are complex lines also along the boundary.
--
--   **Formalization Note** $J$-holomorphy on $D$ is `JHolomorphic.IsJHolomorphicOn J (ball 0 1) u`; $C^1$ on $\bar D$ is `ContDiffOn ℝ 1 u (closedBall 0 1)`; $J(u(z))^2=-1$ is `(J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E`; $Du(z)$ is `fderivWithin ℝ u (closedBall 0 1) z`.
-- source:
--   D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS Colloquium Publications 52 (2012), § 3.1

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A map `u`, of class `C¹` on the closed unit disk and `J`-holomorphic in the open disk, where
`J` is continuous along `u` and squares to `-1` on the closed disk: its derivative within the
closed disk is complex linear for `J(u z)` at every point of the closed disk, boundary included. -/
theorem fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) := by
  sorry

end FiniteEnergyPlane
