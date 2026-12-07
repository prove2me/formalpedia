-- Prove2me | Theorems.hex_d2.hex_a2.Thm_Kyprianou_Ch10_Grey_log_moment_inner_kernel_bounds
-- name    : Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:57:09.842809+00:00
-- url     : https://prove2.me/theorems/d2a2baea-6a10-524b-94f5-d0dc10e530cd
-- title:
--   The integrated compensated exponential kernel has linear and logarithmic bounds
-- statement:
--   Use a quadratic bound at zero and bound the integrand between half the reciprocal and the reciprocal above two.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds (v : ℝ) (hv0 : 0 ≤ v) :
    let F := fun x : ℝ => (Real.exp (-x) - 1 + x) / x^2
    let H := ∫ x in Ioc (0 : ℝ) v, F x ∂volume
    0 ≤ H ∧ H ≤ v/2 ∧
      (∫⁻ x in Ioc (0 : ℝ) v, ENNReal.ofReal (F x) ∂volume) = ENNReal.ofReal H ∧
      (2 ≤ v → (1/2 : ℝ)*Real.log (v/2) ≤ H ∧ H ≤ 1 + Real.log (v/2)) := by sorry
