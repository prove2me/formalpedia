-- Prove2me | Theorems.hex_9a.hex_40.Thm_FiniteEnergyPlane_exists_holomorphic_im_eq_on_sphere
-- name    : FiniteEnergyPlane.exists_holomorphic_im_eq_on_sphere
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T15:03:48.565102+00:00
-- url     : https://prove2.me/theorems/9a403b76-7f9c-5979-8e05-a74a4a25aa33
-- title:
--   Holomorphic functions on the disk, smooth up to the boundary, with prescribed imaginary part on the circle
-- statement:
--   Let $\psi:\mathbb{C}\to\mathbb{R}$ be smooth. Then there is a function $H:\mathbb{C}\to\mathbb{C}$ that is smooth on the closed unit disk $\overline{D}$ (derivatives at boundary points taken within $\overline{D}$), holomorphic in the open disk $D$, and satisfies
--   $$\operatorname{Im} H(\zeta)=\psi(\zeta)\qquad\text{for all } |\zeta|=1.$$
--
--   Role: the Schwarz boundary value problem on the disk with smooth data has a solution that is smooth up to the boundary; it is used to correct a particular solution of a $\bar\partial$-equation so that it satisfies a totally real boundary condition.
--
--   **Formalization Note** Only the values of $\psi$ on the unit circle matter; $\psi$ is taken smooth on all of $\mathbb{C}$ for convenience. Smoothness is `ContDiffOn ℝ ∞ H (closedBall 0 1)`, holomorphy is `DifferentiableOn ℂ H (ball 0 1)`.
-- source:
--   Standard (Schwarz problem on the disk); used for the disk Riemann–Hilbert problem in U. Hryniewicz, J. Symplectic Geom. 12 (2014), § 3

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- For every smooth `ψ : ℂ → ℝ` there is a function `H` that is smooth on the closed unit disk,
holomorphic in the open disk, and has imaginary part `ψ` on the unit circle. -/
theorem exists_holomorphic_im_eq_on_sphere (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H (closedBall 0 1) ∧ DifferentiableOn ℂ H (ball 0 1) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (H ζ).im = ψ ζ := by
  sorry

end FiniteEnergyPlane
