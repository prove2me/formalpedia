-- Prove2me | Theorems.hex_8e.hex_14.Thm_Young_Hybrid_integral_gauss_mul
-- name    : Young.Hybrid.integral_gauss_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.726046+00:00
-- url     : https://prove2.me/theorems/8e1489e0-4f8f-5756-a951-3ef1a635de74
-- title:
--   Integral of a product of two Gaussians
-- statement:
--   $\int  e^{-a(x-u)^2} e^{-a(x-v)^2} dx = \sqrt(\pi /(2a)) e^{-a(u-v)^2/2}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Gaussian`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean#L48-L71

import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.integral_gauss_mul {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    ∫ x : ℝ, ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ) =
      (Real.sqrt (Real.pi / (2 * a)) : ℂ) * cexp (-((a * (u - v) ^ 2 / 2 : ℝ) : ℂ)) := by sorry
