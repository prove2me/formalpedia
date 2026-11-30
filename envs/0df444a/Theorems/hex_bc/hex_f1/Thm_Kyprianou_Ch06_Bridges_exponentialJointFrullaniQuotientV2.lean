-- Prove2me | Theorems.hex_bc.hex_f1.Thm_Kyprianou_Ch06_Bridges_exponentialJointFrullaniQuotientV2
-- name    : Kyprianou.Ch06.Bridges.exponentialJointFrullaniQuotientV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:24:19.451135+00:00
-- url     : https://prove2.me/theorems/bcf1a97e-d9ac-5200-bd79-7ad705e79e00
-- title:
--   Exponential of the unrestricted joint Frullani integral is the resolvent quotient
-- statement:
--   Apply the existing complex Frullani theorem at beta=1. Negating its integrand gives the jump exponent, and exp(-log(1-z/p)) is the reciprocal of 1-z/p. The denominator is nonzero because p>0 and Re z≤0.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set
set_option autoImplicit false

/-- Exponential of the unrestricted joint Frullani integral. -/
theorem Kyprianou.Ch06.Bridges.exponentialJointFrullaniQuotientV2 (p : Real) (z : Complex) (hp : 0 < p) (hz : z.re ≤ 0) :
    Complex.exp (∫ r in Ioi (0 : Real),
      (Complex.exp (z * (r : Complex)) - 1) *
        Complex.exp (-(p : Complex) * (r : Complex)) / (r : Complex)) =
      (p : Complex) / ((p : Complex) - z) := by
  sorry
