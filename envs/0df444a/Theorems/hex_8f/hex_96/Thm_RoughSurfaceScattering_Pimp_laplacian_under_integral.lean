-- Prove2me | Theorems.hex_8f.hex_96.Thm_RoughSurfaceScattering_Pimp_laplacian_under_integral
-- name    : RoughSurfaceScattering.Pimp_laplacian_under_integral
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:55:38.60806+00:00
-- url     : https://prove2.me/theorems/8f969e52-6994-5d8b-a8ce-e4f43f1f6e54
-- title:
--   Differentiating P_k^+ twice under the integral sign
-- statement:
--   Let $k>0$ and $z=x-r$ with $z_2>0$. Write $\rho=|z|$, $\tau=1+it$, and $S(t)=\sqrt t\,(t-2i)^{1/2}$ (principal branch). Let $F(z,t)$ be the integrand of $P_k^+$ including its prefactor:
--   $$F(z,t)=\frac{\rho e^{ik\rho}}{\pi}\cdot\frac{t^{-1/2}e^{-k\rho t}\,(\rho+z_2\tau)}{(t-2i)^{1/2}(\rho t-i(\rho+z_2))^2},$$
--   so that $P_k^+(z)=\int_0^\infty F(z,t)\,dt$. Let
--   $$Q(z,t)=\frac{i}{\pi}e^{ik\rho\tau}\,(-S(t))\Big[\frac{ik(\rho+z_2\tau)}{(\rho\tau+z_2)^2}+\frac{\tau z_2\rho+2\rho^2-z_2^2}{\rho(\rho\tau+z_2)^3}\Big].$$
--   For $r_2<x_2$:
--   $$\Delta_x P_k^+(x-r)+k^2P_k^+(x-r)=\int_0^\infty\big(\Delta_xF(x-r,t)+k^2F(x-r,t)\big)\,dt,$$
--   and the integrand on the right is integrable on $(0,\infty)$.
--
--   *Proof sketch.*
--   - Fix a small ball $B$ around $x$ inside $\{x'_2>r_2\}$. On $B$, $\rho$ is bounded below and $z_2>0$.
--   - So $|\rho t-i(\rho+z_2)|\ge c(1+t)$ and $|t-2i|^{1/2}\ge c$.
--   - The $x$-derivatives of $F$ up to order 2 are bounded by $C\,t^{-1/2}(1+t)^2e^{-c t}$, uniformly on $B$. This bound is integrable on $(0,\infty)$.
--   - Apply `hasFDerivAt_integral_of_dominated_of_fderiv_le` twice, then linearity of the integral. The prefactor $\rho e^{ik\rho}/\pi$ is moved inside with `integral_mul_left`.
-- source:
--   S. N. Chandler-Wilde and D. C. Hothersall, Efficient calculation of the Green function for acoustic propagation above a homogeneous impedance plane, J. Sound Vib. 180 (1995) 705-724 (the integral representation of P_k); S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840; C. Wu and J. Yang, arXiv:2406.06129v2, eq. (2.7)-(2.8). The pointwise identity below was checked symbolically (SymPy) and numerically.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Differentiation of `P_k^+(· - r)` under the `t`-integral (twice), with integrability of the
resulting integrand. -/
theorem Pimp_laplacian_under_integral (k : ℝ) (hk : 0 < k) (r x : R2) (hx : r 1 < x 1) :
    Laplacian.laplacian (fun x' => Pimp k 1 (x' - r)) x + (k : ℂ) ^ 2 * Pimp k 1 (x - r) =
      ∫ t in Set.Ioi (0 : ℝ), (Laplacian.laplacian ((fun x' : R2 => (((‖x' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x' - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x' - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x' - r‖ + ((1 : ℝ) : ℂ) * (x' - r) 1)) ^ 2)))) : R2 → ℂ) x +
      (k : ℂ) ^ 2 * (((‖x - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x - r‖ + ((1 : ℝ) : ℂ) * (x - r) 1)) ^ 2)))) ∧
    IntegrableOn (fun t : ℝ => (Laplacian.laplacian ((fun x' : R2 => (((‖x' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x' - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x' - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x' - r‖ + ((1 : ℝ) : ℂ) * (x' - r) 1)) ^ 2)))) : R2 → ℂ) x +
      (k : ℂ) ^ 2 * (((‖x - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x - r‖ + ((1 : ℝ) : ℂ) * (x - r) 1)) ^ 2))))) (Set.Ioi 0) := by
  sorry

end RoughSurfaceScattering
