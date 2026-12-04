-- Prove2me | Theorems.hex_51.hex_22.Thm_exponentialTailTiltingIdentityV1
-- name    : exponentialTailTiltingIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:45:19.082531+00:00
-- url     : https://prove2.me/theorems/51229b00-ab01-5d6a-9e4d-0e8d3ce39487
-- title:
--   Exactly untwist an exponentially tilted forward tail
-- statement:
--   Exponential tilting by exp(nu times y) and forward tail testing with exp(-nu times (y-x)) produce exactly the original strict-tail mass multiplied by exp(nu times x). Works for arbitrary positive measures without a finiteness assumption.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem exponentialTailTiltingIdentityV1 (U : Measure ℝ) (ν x : ℝ) :
    (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-ν*(y-x)))
      ∂(U.withDensity (fun y => ENNReal.ofReal (Real.exp (ν*y))))) =
      ENNReal.ofReal (Real.exp (ν*x)) * U (Ioi x) := by sorry
