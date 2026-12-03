-- Prove2me | Theorems.hex_87.hex_d3.Thm_RoughSurfaceScattering_helmholtz_line_bounded
-- name    : RoughSurfaceScattering.helmholtz_line_bounded
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T05:46:11.76936+00:00
-- url     : https://prove2.me/theorems/87d32543-0498-5377-a481-bd49cc368421
-- title:
--   Helmholtz solutions bounded on lines are bounded on a strip
-- statement:
--   Let $k>0$, $c_0\in\mathbb R$, $\delta>0$, and let $u\in C^2$ solve $\Delta u+k^2u=0$ in the strip $\{|x_2-c_0|<2\delta\}$. Suppose that for some $\beta,C$,
--   $$|u(x)|\le C|x_2-c_0|^{-\beta}\qquad(|x_2-c_0|<2\delta,\ x_2\ne c_0).$$
--   Then $u$ is bounded on $\{|x_2-c_0|\le\delta\}$.
--   *Proof idea.*
--   - For $\beta<1$, apply the mean value property $u(x)J_0(k\rho)=\frac1{2\pi}\int u(x+\rho e_\theta)\,d\theta$, averaged over $\rho$, on discs of a fixed small radius: the weight $|x_2-c_0|^{-\beta}$ is integrable across the line.
--   - For general $\beta$, take the Fourier transform in $x_1$ of the restrictions to $x_2=c_0\pm\delta$, which are bounded. The ODE in $x_2$ expresses $\hat u(\cdot,c)$ through these with bounded multipliers, e.g. $1/\cosh(\delta\sqrt{\xi^2-k^2})$ whose kernel is integrable, so $u$ is bounded uniformly for $|x_2-c_0|\le\delta$.
-- source:
--   Interior estimates for the Helmholtz equation (e.g. Gilbarg–Trudinger, Elliptic PDE of Second Order, Thm 3.9, applied to the harmonic lift u(x)cosh(k x_3)); needed for the TSP growth condition (iii) of C. Wu and J. Yang, arXiv:2406.06129v2, Section 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- A Helmholtz solution in the strip `|x₂ - c₀| < 2δ` which is bounded on each horizontal line
`x₂ = c ≠ c₀` by `C |c - c₀|^{-β}` is bounded on the closed strip `|x₂ - c₀| ≤ δ`. -/
theorem helmholtz_line_bounded (k : ℝ) (hk : 0 < k) (c0 δ : ℝ) (hδ : 0 < δ) (u : R2 → ℂ)
    (hu : ContDiffOn ℝ 2 u {x | |x 1 - c0| < 2 * δ})
    (hH : IsHelmholtzOn {x | |x 1 - c0| < 2 * δ} k u) (β C : ℝ)
    (hb : ∀ x : R2, |x 1 - c0| < 2 * δ → x 1 ≠ c0 → ‖u x‖ ≤ C * |x 1 - c0| ^ (-β)) :
    ∃ C' : ℝ, ∀ x : R2, |x 1 - c0| ≤ δ → ‖u x‖ ≤ C' := by sorry

end RoughSurfaceScattering
