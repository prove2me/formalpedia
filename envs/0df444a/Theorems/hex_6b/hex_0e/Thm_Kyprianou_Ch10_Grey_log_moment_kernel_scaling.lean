-- Prove2me | Theorems.hex_6b.hex_0e.Thm_Kyprianou_Ch10_Grey_log_moment_kernel_scaling
-- name    : Kyprianou.Ch10.Grey.log_moment_kernel_scaling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:53:52.951833+00:00
-- url     : https://prove2.me/theorems/6b0edc91-9558-531d-b4a1-dfdc8f763a20
-- title:
--   The log-moment kernel scales by the jump size
-- statement:
--   Push the restricted Lebesgue measure through positive multiplication and simplify the quadratic denominator. The zero multiplier follows directly.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem Kyprianou.Ch10.Grey.log_moment_kernel_scaling (a z : ℝ) (hz : 0 ≤ z) :
    (∫⁻ s in Ioc (0 : ℝ) a,
      ENNReal.ofReal ((Real.exp (-(s*z)) - 1 + s*z) / s^2) ∂volume) =
    ENNReal.ofReal z * (∫⁻ r in Ioc (0 : ℝ) (a*z),
      ENNReal.ofReal ((Real.exp (-r) - 1 + r) / r^2) ∂volume) := by sorry
