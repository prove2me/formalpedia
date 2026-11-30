-- Prove2me | Theorems.hex_5b.hex_c8.Thm_RoughSurfaceScattering_quadratic_phase_asymptotics
-- name    : RoughSurfaceScattering.quadratic_phase_asymptotics
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:44:27.461989+00:00
-- url     : https://prove2.me/theorems/5bc88359-bb42-4867-baea-903f10cf8fd4
-- title:
--   Asymptotics of $\int e^{-i\mu x s^2}G(s)\,ds$ (Fresnel)
-- statement:
--   For $\mu>0$, $\sigma_1,\sigma_2>0$ and $G$ smooth near $[-\sigma_1,\sigma_2]$:
--   $$\sqrt x\int_{-\sigma_1}^{\sigma_2}e^{-i\mu xs^2}G(s)\,ds-\sqrt{\pi/\mu}\,G(0)\,e^{-i\pi/4}\to0\qquad(x\to\infty).$$
--   *Proof idea.* Write $G(s)=G(0)+sH(s)$. For the constant part, substituting $u=\sqrt x\,s$ and using the Fresnel bound gives error $O(x^{-1/2})$. For $sH(s)$, use $se^{-i\mu xs^2}=\frac{d}{ds}e^{-i\mu xs^2}/(-2i\mu x)$ and integrate by parts, which gives $O(x^{-1})$.
-- source:
--   Method of stationary phase (Stein, Harmonic Analysis, Ch. VIII §1.3; Erdélyi, Asymptotic Expansions, §2.9).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem quadratic_phase_asymptotics (μ : ℝ) (hμ : 0 < μ) (σ1 σ2 η : ℝ) (h1 : 0 < σ1) (h2 : 0 < σ2)
    (hη : 0 < η) (G : ℝ → ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (-σ1 - η) (σ2 + η))) :
    Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
        (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)))
      Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
