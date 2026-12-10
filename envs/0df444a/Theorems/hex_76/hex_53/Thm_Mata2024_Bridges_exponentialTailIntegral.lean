-- Prove2me | Theorems.hex_76.hex_53.Thm_Mata2024_Bridges_exponentialTailIntegral
-- name    : Mata2024.Bridges.exponentialTailIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:30:36.79964+00:00
-- url     : https://prove2.me/theorems/7653c057-c0e1-5051-a868-eecb0714414b
-- title:
--   Nonnegative exponential density tail integral
-- statement:
--   Nonnegative exponential density tail integral. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialTailIntegral (q : ℝ) (hq : 0 < q) (u : ℝ) :
    (∫⁻ t in Ici u, ENNReal.ofReal (q * Real.exp (-q*t))) = ENNReal.ofReal (Real.exp (-q*u)) := by sorry
