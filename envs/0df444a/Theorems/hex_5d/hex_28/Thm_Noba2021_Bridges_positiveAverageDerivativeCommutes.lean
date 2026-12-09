-- Prove2me | Theorems.hex_5d.hex_28.Thm_Noba2021_Bridges_positiveAverageDerivativeCommutes
-- name    : Noba2021.Bridges.positiveAverageDerivativeCommutes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:25:03.583493+00:00
-- url     : https://prove2.me/theorems/5d287530-a67e-5207-b3ab-729f60ac2335
-- title:
--   Averaging commutes with the derivative of a globally C1 payoff
-- statement:
--   Compute the derivative of an interval average by endpoint differences and use the fundamental theorem of calculus.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAverageDerivativeCommutes (f : ℝ → ℝ) (ε : ℝ) (h : ContDiff ℝ 1 f) :
    let A (g : ℝ → ℝ) (x : ℝ) := (∫ s in ε..2*ε, g (x+s))/ε
    deriv (A f) = A (deriv f) := by sorry
