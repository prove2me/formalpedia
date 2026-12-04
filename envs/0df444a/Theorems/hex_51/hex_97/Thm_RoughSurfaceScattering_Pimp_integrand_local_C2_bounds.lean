-- Prove2me | Theorems.hex_51.hex_97.Thm_RoughSurfaceScattering_Pimp_integrand_local_C2_bounds
-- name    : RoughSurfaceScattering.Pimp_integrand_local_C2_bounds
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T09:34:51.960831+00:00
-- url     : https://prove2.me/theorems/51977982-f79b-587e-88d0-37cd3ac6d1fb
-- title:
--   Local C^2 regularity and integrable domination of the P_k^+ integrand
-- statement:
--   Let $k>0$ and $x_2>r_2$. Let
--   $$F(y,t)=\frac{\rho e^{ik\rho}}{\pi}\cdot\frac{t^{-1/2}e^{-k\rho t}\,(\rho+z_2(1+it))}{(t-2i)^{1/2}(\rho t-i(\rho+z_2))^2},$$
--   where $z=y-r$ and $\rho=|z|$. This is the integrand of $P_k^+(y-r)$ including its prefactor. Then there are $\varepsilon>0$ and $b\in L^1(0,\infty)$ such that:
--   - $F$ is $C^2$ on $B(x,\varepsilon)\times(0,\infty)$;
--   - $|F(y,t)|,\ \|D_yF(y,t)\|,\ \|D_y^2F(y,t)\|\le b(t)$ for all $t>0$ and $y\in B(x,\varepsilon)$.
--
--   *Proof sketch.*
--   1. Take $\varepsilon=(x_2-r_2)/2$. On the ball, $z_2\ge\varepsilon$ and $\varepsilon\le\rho\le R$.
--   2. Smoothness: $y\mapsto\rho$ is smooth away from $z=0$; $t^{-1/2}$ is smooth for $t>0$; $(t-2i)^{1/2}$ is smooth since $t-2i$ lies in the slit plane. The denominator $\rho t-i(\rho+z_2)$ has imaginary part $-(\rho+z_2)\ne0$.
--   3. Bounds: $|\rho t-i(\rho+z_2)|\ge\varepsilon(1+t)$ and $|t-2i|^{1/2}\ge\sqrt2$.
--      - Each $y$-derivative falls on $e^{-k\rho t}$, producing a factor $\le kt$, or on rational and smooth factors, which stay bounded by the polynomial growth in $t$.
--      - So all three quantities are $\le C\,t^{-1/2}(1+t)^4e^{-k\varepsilon t}$, which is integrable on $(0,\infty)$.
-- source:
--   Standard differentiation under the integral sign (dominated convergence + mean value theorem), e.g. G. B. Folland, Real Analysis, 2nd ed., Thm 2.27; Mathlib `hasFDerivAt_integral_of_dominated_of_fderiv_le`. For the P_k^+ integrand: S. N. Chandler-Wilde and D. C. Hothersall, J. Sound Vib. 180 (1995) 705-724; C. Wu and J. Yang, arXiv:2406.06129v2, eq. (2.7)-(2.8).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Local `C²` regularity and uniform domination of the `P_k^+` integrand (with its prefactor)
near a point `x` with `x₂ > r₂`. -/
theorem Pimp_integrand_local_C2_bounds (k : ℝ) (hk : 0 < k) (r x : R2) (hx : r 1 < x 1) :
    ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ContDiffOn ℝ 2 (fun p : R2 × ℝ => (((‖p.1 - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖p.1 - r‖) / Real.pi) *
        ((((p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖p.1 - r‖ * (p.2)) : ℝ) : ℂ) *
          ((‖p.1 - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (p.1 - r) 1 * (1 + Complex.I * (p.2))) /
          (((((p.2) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖p.1 - r‖ : ℂ) * ((p.2) : ℝ) - Complex.I * (‖p.1 - r‖ + ((1 : ℝ) : ℂ) * (p.1 - r) 1)) ^ 2))))
        (Metric.ball x ε ×ˢ Set.Ioi 0) ∧
      ∀ t > (0 : ℝ), ∀ y ∈ Metric.ball x ε,
        ‖(((‖y - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y - r) 1 * (1 + Complex.I * (t))) /
          (((((t) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y - r‖ : ℂ) * ((t) : ℝ) - Complex.I * (‖y - r‖ + ((1 : ℝ) : ℂ) * (y - r) 1)) ^ 2)))‖ ≤ bound t ∧
        ‖fderiv ℝ (fun y' : R2 => (((‖y' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y' - r) 1 * (1 + Complex.I * (t))) /
          (((((t) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y' - r‖ : ℂ) * ((t) : ℝ) - Complex.I * (‖y' - r‖ + ((1 : ℝ) : ℂ) * (y' - r) 1)) ^ 2)))) y‖ ≤ bound t ∧
        ‖iteratedFDeriv ℝ 2 (fun y' : R2 => (((‖y' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y' - r) 1 * (1 + Complex.I * (t))) /
          (((((t) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y' - r‖ : ℂ) * ((t) : ℝ) - Complex.I * (‖y' - r‖ + ((1 : ℝ) : ℂ) * (y' - r) 1)) ^ 2)))) y‖ ≤ bound t := by
  sorry

end RoughSurfaceScattering
