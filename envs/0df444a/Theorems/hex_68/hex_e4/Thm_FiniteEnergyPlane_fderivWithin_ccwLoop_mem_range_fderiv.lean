-- Prove2me | Theorems.hex_68.hex_e4.Thm_FiniteEnergyPlane_fderivWithin_ccwLoop_mem_range_fderiv
-- name    : FiniteEnergyPlane.fderivWithin_ccwLoop_mem_range_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:37:32.044329+00:00
-- url     : https://prove2.me/theorems/68e4fecb-099a-51c7-8232-a7e6cdc3c218
-- title:
--   Boundary tangents of a disk whose boundary loop runs on an immersed surface
-- statement:
--   Let $F$ be a finite-dimensional real normed space, $e:\mathbb{C}\to F$ of class $C^1$, $c:\mathbb{R}\to\mathbb{C}$ continuous with $De(c(t))$ injective for every $t$, and $u:\mathbb{C}\to F$ of class $C^1$ on the closed unit disk $\bar D$ with $u(e^{2\pi it})=e(c(t))$ for all $t$. Then for every $t$
--   $$Du(e^{2\pi it})\,\big(i e^{2\pi it}\big)\in De(c(t))\,\mathbb{R}^2,$$
--   where $Du$ is the derivative of $u$ within $\bar D$.
--
--   Role: the tangent of the boundary loop of a disk with boundary on an immersed surface lies in the tangent plane of the surface; this is the boundary condition satisfied by the infinitesimal rotations of such a disk.
--
--   **Formalization Note** $e^{2\pi it}$ is `ccwLoop 1 t`, $Du$ on $\bar D$ is `fderivWithin ℝ u (closedBall 0 1)`, and the tangent plane is `Set.range (fderiv ℝ e (c t))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Boundary tangents of a map whose boundary loop runs on an immersed surface. Let `e : ℂ → F` be `C¹`
with injective derivative at the points `c t`, let `c` be continuous, and let `u` be `C¹` on the closed
unit disk with `u(e^{2πit}) = e(c(t))` for all `t`. Then the derivative of `u` (within the closed disk)
at `e^{2πit}` in the tangent direction `i e^{2πit}` of the circle lies in the tangent plane
`De(c(t)) ℝ²`. -/
theorem fderivWithin_ccwLoop_mem_range_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ 1 e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t))) (u : ℂ → F)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (huc : ∀ t, u (ccwLoop 1 t) = e (c t)) (t : ℝ) :
    fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∈
      Set.range (fderiv ℝ e (c t)) := by
  sorry

end FiniteEnergyPlane
