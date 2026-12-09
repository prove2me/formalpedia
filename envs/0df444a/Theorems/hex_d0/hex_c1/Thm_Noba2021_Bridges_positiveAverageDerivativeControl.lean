-- Prove2me | Theorems.hex_d0.hex_c1.Thm_Noba2021_Bridges_positiveAverageDerivativeControl
-- name    : Noba2021.Bridges.positiveAverageDerivativeControl
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:24:11.485079+00:00
-- url     : https://prove2.me/theorems/d0c13908-dd80-5a63-8706-fff86370aa29
-- title:
--   Derivative bounds for a one-sided interval average
-- statement:
--   Differentiate by finite differences and bound both the derivative and its Lipschitz constant using the original global slope bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAverageDerivativeControl (f : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) (L : ℝ≥0)
    (hL : LipschitzWith L f) : 
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    (∀ x, |deriv A x| ≤ (L:ℝ)) ∧ LipschitzWith (2*L/ε.toNNReal) (deriv A) := by sorry
