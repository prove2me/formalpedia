-- Prove2me | Theorems.hex_55.hex_be.Thm_Noba2021_Bridges_inverseSquareTailMass
-- name    : Noba2021.Bridges.inverseSquareTailMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:45:32.911244+00:00
-- url     : https://prove2.me/theorems/55be483f-8080-5de4-943d-d739bc9a0299
-- title:
--   Inverse square tail mass
-- statement:
--   The nonnegative integral of twice the inverse square on a positive half-line is twice the reciprocal of its lower endpoint.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.inverseSquareTailMass (a : ℝ) (ha : 0 < a) :
    ∫⁻ s in Ioi a, ENNReal.ofReal (2 / s ^ 2) ∂volume = ENNReal.ofReal (2 / a) := by sorry
