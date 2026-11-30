-- Prove2me | Theorems.hex_cc.hex_d9.Thm_RoughSurfaceScattering_log_gauss_integral
-- name    : RoughSurfaceScattering.log_gauss_integral
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T09:25:43.900442+00:00
-- url     : https://prove2.me/theorems/ccd988cc-27e1-4d96-81a3-de8d2c6d8915
-- title:
--   $\int_0^\infty e^{-bu^2}\log u\,du=-\frac{\sqrt\pi}{4\sqrt b}(\gamma+\log 4b)$ for $\operatorname{Re} b>0$
-- statement:
--   For $b\in\mathbb C$ with $\operatorname{Re}b>0$ (principal branches),
--   $$\int_0^\infty e^{-bu^2}\log u\,du=-\frac{\sqrt\pi}{4\,b^{1/2}}\big(\gamma+\log(4b)\big).$$
--   *Proof idea.* For real $b>0$: differentiate $\int_0^\infty u^{s}e^{-bu^2}du=\frac{\Gamma(\frac{s+1}2)}{2b^{(s+1)/2}}$ at $s=0$, using $\Gamma'(1/2)=\Gamma(1/2)\psi(1/2)=-\sqrt\pi(\gamma+2\log2)$. The value of $\psi(1/2)$ follows from Legendre's duplication formula and $\Gamma'(1)=-\gamma$. Both sides are analytic in $b$ on $\operatorname{Re}b>0$, so the identity extends there.
-- source:
--   Gaussian–logarithmic integral via the Gamma function (Gradshteyn–Ryzhik 4.333; follows from ∫_0^∞ u^{s} e^{-bu²} du = Γ((s+1)/2)/(2 b^{(s+1)/2}) and ψ(1/2) = -γ - 2 log 2).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem log_gauss_integral (b : ℂ) (hb : 0 < b.re) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2) * (Real.log u : ℂ) =
      -((Real.sqrt Real.pi : ℂ) / (4 * b ^ (1 / 2 : ℂ))) *
        ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * b)) := by sorry

end RoughSurfaceScattering
