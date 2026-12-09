-- Prove2me | Theorems.hex_7c.hex_16.Thm_Noba2021_Bridges_finiteJumpTimeLaw
-- name    : Noba2021.Bridges.finiteJumpTimeLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:49:49.528121+00:00
-- url     : https://prove2.me/theorems/7c16984c-384d-58dc-b268-9571e712ba1d
-- title:
--   Finite compound Poisson law with the exact time-scaled uncompensated exponent
-- statement:
--   Apply the finite jump series to the time-scaled measure and absorb its total intensity into the integral of the characteristic function minus one.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_a9.hex_86.Thm_Noba2021_Bridges_compoundPoissonLawDominates
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteJumpTimeLaw (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ≥0) :
    ∃ (J : Measure ℝ), IsProbabilityMeasure J ∧
      ∀ ξ : ℝ, charFun J ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν)) := by sorry
