-- Prove2me | Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
-- name    : RoughSurfaceScattering.besselY0_asymptotics
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:16:29.826611+00:00
-- url     : https://prove2.me/theorems/b55c1879-d156-5720-b8cc-b77ddcd74963
-- title:
--   Large-argument asymptotics of $Y_0$ and $Y_0'$
-- statement:
--   With $Y_0$ defined by its series ($\log$ term, harmonic numbers):
--   $$\sqrt x\,Y_0(x)-\sqrt{2/\pi}\sin(x-\pi/4)\to0,\qquad \sqrt x\,Y_0'(x)-\sqrt{2/\pi}\cos(x-\pi/4)\to0\quad(x\to\infty).$$
--   *Proof idea.* Use the integral representation $Y_0(x)=-\frac2\pi\int_0^\infty\cos(x\cosh t)\,dt$ (equivalently $H_0^{(1)}(x)=\frac{2}{i\pi}\int_1^\infty\frac{e^{ixt}}{\sqrt{t^2-1}}dt$), identified with the series via the Laplace transform / Mellin–Barnes argument, followed by stationary phase. The derivative follows from $Y_0'=-Y_1$.
-- source:
--   Classical large-argument asymptotics of Bessel functions (DLMF 10.17.3; Watson, Treatise, §7.21); used for Φ_k = (i/4)H_0^{(1)}(k|x-y|) in C. Wu and J. Yang, arXiv:2406.06129v2, Section 2, eq. (2.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem besselY0_asymptotics :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * besselY0 x -
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * deriv besselY0 x -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
