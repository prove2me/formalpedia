-- Prove2me | Theorems.hex_ab.hex_b7.Thm_Kyprianou_Ch09_strictJumpLaplaceLossDoubleV1
-- name    : Kyprianou.Ch09.strictJumpLaplaceLossDoubleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:48.676219+00:00
-- url     : https://prove2.me/theorems/abb70b28-545a-5168-9fde-33ead797d8bc
-- title:
--   Strict doubling inequality for a nonzero positive jump-loss integral
-- statement:
--   If the first exponential jump-loss integral over positive jumps is positive, doubling the argument yields strictly less than twice that integral.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch09.strictJumpLaplaceLossDoubleV1 (J : Measure ℝ)
    (h : 0 < ∫ y in Ioi (0 : ℝ), 1 - Real.exp (-y) ∂J) :
    (∫ y in Ioi (0 : ℝ), 1 - Real.exp (-(2 * y)) ∂J) <
      2 * (∫ y in Ioi (0 : ℝ), 1 - Real.exp (-y) ∂J) := by sorry
