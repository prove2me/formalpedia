-- Prove2me | Theorems.hex_72.hex_2b.Thm_RoughSurfaceScattering_besselJ0_integral
-- name    : RoughSurfaceScattering.besselJ0_integral
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:21:31.930802+00:00
-- url     : https://prove2.me/theorems/722b5bf4-1531-48e9-b7b7-b8ef03063117
-- title:
--   Bessel's integral $J_0(x)=\frac1\pi\int_0^\pi\cos(x\sin\theta)\,d\theta$
-- statement:
--   For every real $x$, $J_0(x)=\frac1\pi\int_0^\pi\cos(x\sin\theta)\,d\theta$, where $J_0$ is defined by its power series.
--   *Proof idea.* Expand $\cos(x\sin\theta)$ in its Taylor series and integrate termwise (dominated convergence). Wallis' formula $\int_0^\pi\sin^{2m}=\pi\binom{2m}{m}4^{-m}$ then gives the series of $J_0$.
-- source:
--   Bessel's integral and its large-argument asymptotics (Watson, Treatise on Bessel Functions, §2.2 and §7.21; DLMF 10.9.1 and 10.17.3).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem besselJ0_integral (x : ℝ) :
    besselJ0 x = 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) := by sorry

end RoughSurfaceScattering
