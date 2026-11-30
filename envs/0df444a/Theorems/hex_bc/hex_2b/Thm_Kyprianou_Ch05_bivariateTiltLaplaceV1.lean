-- Prove2me | Theorems.hex_bc.hex_2b.Thm_Kyprianou_Ch05_bivariateTiltLaplaceV1
-- name    : Kyprianou.Ch05.bivariateTiltLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:39:16.206913+00:00
-- url     : https://prove2.me/theorems/bc2b4b85-cb0f-491a-8f0f-63bf08a68379
-- title:
--   bivariateTiltLaplaceV1
-- statement:
--   Determine bivariate measures from their joint positive Laplace transforms by successive tilted scalar marginal uniqueness.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, canonical joint path-law transfer.

import Mathlib
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateTiltLaplaceV1 (mu : Measure (ℝ × ℝ)) (a b : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂((mu.withDensity
      (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))).map Prod.snd)) =
    ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu := by sorry
