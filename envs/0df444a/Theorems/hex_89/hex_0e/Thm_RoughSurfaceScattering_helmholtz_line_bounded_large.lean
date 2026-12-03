-- Prove2me | Theorems.hex_89.hex_0e.Thm_RoughSurfaceScattering_helmholtz_line_bounded_large
-- name    : RoughSurfaceScattering.helmholtz_line_bounded_large
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T06:01:51.148037+00:00
-- url     : https://prove2.me/theorems/890e7a66-67a0-52db-8875-081e77749940
-- title:
--   Helmholtz solutions bounded on lines are bounded on a strip (exponent β ≥ 1)
-- statement:
--   Let $k>0$, $\beta\ge1$, and let $u\in C^2$ solve $\Delta u+k^2u=0$ in $\{|x_2-c_0|<2\delta\}$ with $|u(x)|\le C|x_2-c_0|^{-\beta}$ for $x_2\ne c_0$. Then $u$ is bounded on $\{|x_2-c_0|\le\delta\}$.
--   *Proof idea.* The restrictions $u(\cdot,c_0\pm\delta)$ are bounded. Taking the Fourier transform in $x_1$ (in the sense of tempered distributions), the Helmholtz equation becomes the ODE $\partial_2^2\hat u=(\xi^2-k^2)\hat u$. This expresses $\hat u(\cdot,c)$, for $|c-c_0|\le\delta$, through $\hat u(\cdot,c_0\pm\delta)$ with bounded multipliers whose kernels are integrable, after shrinking $\delta$ so that $\delta k<\pi/2$. (The case $\beta<1$ is proved separately by the mean value property.)
-- source:
--   Phragmen-Lindelof / Fourier-transform estimates for the Helmholtz equation in a strip; needed for the TSP growth condition (iii) of C. Wu and J. Yang, arXiv:2406.06129v2, Section 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- `helmholtz_line_bounded` for growth exponents `β ≥ 1`, where the singular weight is not
integrable across the line. -/
theorem helmholtz_line_bounded_large (k : ℝ) (hk : 0 < k) (c0 δ : ℝ) (hδ : 0 < δ) (u : R2 → ℂ)
    (hu : ContDiffOn ℝ 2 u {x | |x 1 - c0| < 2 * δ})
    (hH : IsHelmholtzOn {x | |x 1 - c0| < 2 * δ} k u) (β C : ℝ) (hβ : 1 ≤ β)
    (hb : ∀ x : R2, |x 1 - c0| < 2 * δ → x 1 ≠ c0 → ‖u x‖ ≤ C * |x 1 - c0| ^ (-β)) :
    ∃ C' : ℝ, ∀ x : R2, |x 1 - c0| ≤ δ → ‖u x‖ ≤ C' := by sorry

end RoughSurfaceScattering
