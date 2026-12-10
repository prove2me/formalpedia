-- Prove2me | Theorems.hex_a9.hex_92.Thm_Mata2024_Bridges_stoppedDiscountAverage
-- name    : Mata2024.Bridges.stoppedDiscountAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:30:45.647605+00:00
-- url     : https://prove2.me/theorems/a9925cee-fdf1-5202-a3c0-01e57332e9c0
-- title:
--   Stieltjes cash integrated over an independent strict horizon
-- statement:
--   Stieltjes cash integrated over an independent strict horizon. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedDiscountAverage (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hν : ∀ᵐ s ∂ν, 0 ≤ s) (q r : ℝ)
    (hμ : ∀ s ≥ 0, μ (Ioi s) = ENNReal.ofReal (Real.exp (-r*s))) :
    (∫⁻ a, (∫⁻ s in Ico (0:ℝ) a, ENNReal.ofReal (Real.exp (-q*s)) ∂ν) ∂μ) =
      ∫⁻ s, ENNReal.ofReal (Real.exp (-(q+r)*s)) ∂ν := by sorry
