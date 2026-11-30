-- Prove2me | Theorems.hex_c5.hex_ac.Thm_RoughSurfaceScattering_bessel_poisson_asymptotics
-- name    : RoughSurfaceScattering.bessel_poisson_asymptotics
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T08:25:02.441271+00:00
-- url     : https://prove2.me/theorems/c5ac8248-e6a2-4f31-9137-bba9af92a2ed
-- title:
--   Large-argument asymptotics of the Poisson integral for $Y_0$
-- statement:
--   Let $P(x)=\frac4{\pi^2}\int_0^{\pi/2}\cos(x\cos\theta)\big(\gamma+\log(2x)+2\log\sin\theta\big)d\theta$, which equals $Y_0(x)$ for $x>0$ (proved). Then
--   $$\sqrt xP(x)-\sqrt{2/\pi}\sin(x-\pi/4)\to0,\qquad\sqrt xP'(x)-\sqrt{2/\pi}\cos(x-\pi/4)\to0 .$$
--   *Proof idea.* Split off $\frac{2}{\pi}(\gamma+\log 2x)J_0(x)$, using $\frac2\pi\int_0^{\pi/2}\cos(x\cos\theta)d\theta=J_0(x)$. The remaining $\frac8{\pi^2}\int_0^{\pi/2}\cos(x\cos\theta)\log\sin\theta\,d\theta$ has a logarithmic singularity at the stationary point $\theta=0$. Its expansion produces $-\frac2\pi(\gamma+\log 2x)J_0(x)+\sqrt{2/(\pi x)}\sin(x-\pi/4)+o(x^{-1/2})$, e.g. via $\int_0^\infty e^{-ixu}u^{-1/2}\log u\,du$ (derivative in the exponent of the Fresnel/Gamma integral). Equivalently, use the Mehler–Sonine form $Y_0(x)=-\frac2\pi\int_0^\infty\cos(x\cosh t)dt$.
-- source:
--   Poisson-type integral for Y_0 (Watson, Treatise, §6.21; DLMF 10.9.?) and its large-argument asymptotics (DLMF 10.17.3).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem bessel_poisson_asymptotics :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * (4 / Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (x * Real.cos θ) * (Real.eulerMascheroniConstant + Real.log (2 * x) +
          2 * Real.log (Real.sin θ))) -
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * deriv (fun y : ℝ => 4 / Real.pi ^ 2 *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (y * Real.cos θ) *
          (Real.eulerMascheroniConstant + Real.log (2 * y) + 2 * Real.log (Real.sin θ))) x -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
