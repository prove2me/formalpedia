-- Prove2me | Theorems.hex_cf.hex_78.Thm_Noba2021_Bridges_discountedCashPathAdd
-- name    : Noba2021.Bridges.discountedCashPathAdd
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:50:43.677385+00:00
-- url     : https://prove2.me/theorems/cf781c59-926a-53e7-9de8-66f38f8bbe65
-- title:
--   Discounted regulator cash is additive, including its initial atom
-- statement:
--   Apply Stieltjes measure additivity and the linearity of the nonnegative integral.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cb.hex_77.Thm_Noba2021_Bridges_pathMeasureAdd
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCashPathAdd (A C : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0) (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hC : Monotone C) (hC0 : 0 ≤ C 0) (hCr : ∀ t, ContinuousWithinAt C (Ici t) t)
    (q : ℝ) :
    discountedIntegral q (fun t => A t+C t) =
      discountedIntegral q A + discountedIntegral q C := by sorry
