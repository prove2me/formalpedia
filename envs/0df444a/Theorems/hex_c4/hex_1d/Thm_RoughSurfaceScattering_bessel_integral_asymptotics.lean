-- Prove2me | Theorems.hex_c4.hex_1d.Thm_RoughSurfaceScattering_bessel_integral_asymptotics
-- name    : RoughSurfaceScattering.bessel_integral_asymptotics
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:21:22.229059+00:00
-- url     : https://prove2.me/theorems/c41de234-356c-5a82-a0be-7c5690e55ba9
-- title:
--   Stationary-phase asymptotics of $\frac1\pi\int_0^\pi\cos(x\sin\theta)\,d\theta$
-- statement:
--   Let $F(x)=\frac1\pi\int_0^\pi\cos(x\sin\theta)\,d\theta$. Then
--   $$\sqrt x\,F(x)-\sqrt{2/\pi}\cos(x-\pi/4)\to0,\qquad \sqrt xF'(x)+\sqrt{2/\pi}\sin(x-\pi/4)\to0.$$
--   *Proof idea.* Substitute $t=\sin\theta$: $F(x)=\frac2\pi\int_0^1\frac{\cos xt}{\sqrt{1-t^2}}dt$. The endpoint singularity at $t=1$ produces the leading term, via $\int_0^\infty e^{-ixu}u^{-1/2}du=\sqrt{\pi/x}\,e^{-i\pi/4}$, and integration by parts bounds the remainder by $O(x^{-1})$. Differentiating under the integral gives $F'(x)=-\frac1\pi\int_0^\pi\sin(x\sin\theta)\sin\theta\,d\theta$, which is treated the same way.
-- source:
--   Bessel's integral and its large-argument asymptotics (Watson, Treatise on Bessel Functions, §2.2 and §7.21; DLMF 10.9.1 and 10.17.3).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem bessel_integral_asymptotics :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x *
        (1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x *
        deriv (fun y : ℝ => 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (y * Real.sin θ)) x +
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
