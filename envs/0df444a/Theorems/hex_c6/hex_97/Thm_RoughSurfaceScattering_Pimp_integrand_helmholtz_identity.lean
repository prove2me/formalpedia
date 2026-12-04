-- Prove2me | Theorems.hex_c6.hex_97.Thm_RoughSurfaceScattering_Pimp_integrand_helmholtz_identity
-- name    : RoughSurfaceScattering.Pimp_integrand_helmholtz_identity
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:55:39.296199+00:00
-- url     : https://prove2.me/theorems/c697ff18-f40a-5cac-a339-9210070074bd
-- title:
--   The Helmholtz operator applied to the P_k^+ integrand is an exact t-derivative
-- statement:
--   Let $k>0$ and $z=x-r$ with $z_2>0$. Write $\rho=|z|$, $\tau=1+it$, and $S(t)=\sqrt t\,(t-2i)^{1/2}$ (principal branch). Let $F(z,t)$ be the integrand of $P_k^+$ including its prefactor:
--   $$F(z,t)=\frac{\rho e^{ik\rho}}{\pi}\cdot\frac{t^{-1/2}e^{-k\rho t}\,(\rho+z_2\tau)}{(t-2i)^{1/2}(\rho t-i(\rho+z_2))^2},$$
--   so that $P_k^+(z)=\int_0^\infty F(z,t)\,dt$. Let
--   $$Q(z,t)=\frac{i}{\pi}e^{ik\rho\tau}\,(-S(t))\Big[\frac{ik(\rho+z_2\tau)}{(\rho\tau+z_2)^2}+\frac{\tau z_2\rho+2\rho^2-z_2^2}{\rho(\rho\tau+z_2)^3}\Big].$$
--   For every $t>0$:
--   $$\partial_tQ(x-r,t)=\Delta_x F(x-r,t)+k^2F(x-r,t).$$
--
--   *Proof sketch.*
--   1. In polar coordinates about the vertical axis ($z_2=\rho\cos\theta$), $F\,dt$ is $-\frac1\pi e^{ik\rho\tau}w\,dt$ with $w=\frac{1+\tau\cos\theta}{(\tau+\cos\theta)^2S}$; here $\rho$ cancels from the rational factor.
--   2. Then $(\Delta+k^2)(e^{ik\rho\tau}w)=e^{ik\rho\tau}\big[k^2(1-\tau^2)w+\tfrac{ik\tau}{\rho}w+\tfrac1{\rho^2}w_{\theta\theta}\big]$.
--   3. This equals $\partial_\tau\big[e^{ik\rho\tau}(\beta/\rho+\gamma/\rho^2)\big]$ with $\beta=ik(\tau^2-1)w$ and $\gamma=\tau w+\partial_\tau((1-\tau^2)w)$. The key step is the Legendre-type identity $\partial_\tau\gamma=w_{\theta\theta}$, checked symbolically.
--   4. Converting with $\partial_\tau=-i\partial_t$ and back to Cartesian coordinates gives $Q$.
--
--   A Lean proof is a direct calculus computation: chain rule for $\|\cdot\|$ away from $0$, `cexp`, `cpow` at $t-2i$ (in the slit plane), then `field_simp; ring` using $\rho^2=z_1^2+z_2^2$.
-- source:
--   S. N. Chandler-Wilde and D. C. Hothersall, Efficient calculation of the Green function for acoustic propagation above a homogeneous impedance plane, J. Sound Vib. 180 (1995) 705-724 (the integral representation of P_k); S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840; C. Wu and J. Yang, arXiv:2406.06129v2, eq. (2.7)-(2.8). The pointwise identity below was checked symbolically (SymPy) and numerically.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Pointwise identity: `(Δ + k²)` of the `t`-integrand of `P_k^+` is an exact `t`-derivative. -/
theorem Pimp_integrand_helmholtz_identity (k : ℝ) (hk : 0 < k) (r x : R2) (hx : r 1 < x 1)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖x - r‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖x - r‖ : ℂ) + ((x - r) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖x - r‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((x - r) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((x - r) 1 : ℂ) * ‖x - r‖ + 2 * (‖x - r‖ : ℂ) ^ 2 - ((x - r) 1 : ℂ) ^ 2) /
            ((‖x - r‖ : ℂ) * ((‖x - r‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((x - r) 1 : ℂ)) ^ 3))))
      (Laplacian.laplacian ((fun x' : R2 => (((‖x' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x' - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x' - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x' - r‖ + ((1 : ℝ) : ℂ) * (x' - r) 1)) ^ 2)))) : R2 → ℂ) x +
      (k : ℂ) ^ 2 * (((‖x - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x - r‖ + ((1 : ℝ) : ℂ) * (x - r) 1)) ^ 2)))) t := by
  sorry

end RoughSurfaceScattering
