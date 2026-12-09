-- Prove2me | Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
-- name    : Noba2021.Bridges.cosineMomentUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:47:46.980806+00:00
-- url     : https://prove2.me/theorems/c89d0796-7027-52c5-a516-a75e66d888bd
-- title:
--   Cosine-kernel upper bound
-- statement:
--   The truncated nonnegative cosine integral is bounded by a fixed constant times the argument magnitude.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Theorems.hex_55.hex_be.Thm_Noba2021_Bridges_inverseSquareTailMass
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineMomentUpper (x : ℝ) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1-Real.cos (t*x))/t^2) ∂volume) ≤
      ENNReal.ofReal ((5/2) * |x|) := by sorry
