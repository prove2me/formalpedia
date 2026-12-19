-- Prove2me | Theorems.hex_6f.hex_49.Thm_FiniteEnergyPlane_contDiff_and_transverse_boundary_of_isDiskCurve
-- name    : FiniteEnergyPlane.contDiff_and_transverse_boundary_of_isDiskCurve
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T07:06:03.827093+00:00
-- url     : https://prove2.me/theorems/6f4994cf-35f7-5f70-8ad0-dc3dddeb6419
-- title:
--   Boundary regularity and transversality to the spanning disk for an immersed punctured holomorphic disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped, $J$ a compatible complex structure on $\xi$, $\tilde J$ the associated almost complex structure on $\mathbb R^4\setminus\{0\}$, and $e:B_\rho\to S$ an embedded disk with nicely elliptic point $z_0$. Let $(\Gamma,u)$ be a punctured $\tilde J$-holomorphic disk with boundary on $e(B_\rho)$ (`IsDiskCurve`), and assume that the derivative of $u$ (within the closed disk) is injective at every point of the unit circle. Let $c:\mathbb R\to B_\rho$ satisfy $u(e^{2\pi it})=e(c(t))$ and wind once around $z_0$ (`HasDiskBoundary`).
--
--   Then $c$ is smooth and $1$-periodic, and for every $t$: $c'(t)\neq0$, and $De(c(t))(i\,c'(t))\notin \operatorname{im}Du(e^{2\pi it})$.
--
--   Role: the curve and the spanning disk meet cleanly along the boundary, with tangent spaces intersecting exactly in the boundary direction; this provides a boundary condition for a normal frame of $u$ that is tangent to the spanning disk. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $Du$ is `fderivWithin ℝ u (closedBall 0 1)`; $e^{2\pi it}$ is `ccwLoop 1 t`. Regularity and periodicity of $c$ are conclusions.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `u` be a punctured `J̃`-holomorphic disk with boundary on the embedded spanning disk `e(B_ρ)`
with nicely elliptic point `z₀` (`IsDiskCurve`), whose derivative within the closed disk is injective at
every point of the unit circle. Let `c` be a boundary loop of `u`, i.e. `u(e^{2πit}) = e(c(t))`, winding
once around `z₀`. Then `c` is smooth and `1`-periodic, `c'(t) ≠ 0`, and the vector `De(c(t))(i c'(t))`,
tangent to the spanning disk, is not tangent to `u` at `e^{2πit}`. -/
theorem contDiff_and_transverse_boundary_of_isDiskCurve (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u)
    (himm : ∀ t : ℝ, Function.Injective (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)))
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 ρ) u c) :
    ContDiff ℝ ∞ c ∧ Function.Periodic c 1 ∧ ∀ t : ℝ, deriv c t ≠ 0 ∧
      fderiv ℝ e (c t) (Complex.I * deriv c t) ∉
        Set.range (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)) := by
  sorry

end FiniteEnergyPlane
