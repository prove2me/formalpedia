-- Prove2me | Theorems.hex_a1.hex_e0.Thm_Kyprianou_Ch07_firstSecondIntegratedComplexExponentialV1
-- name    : Kyprianou.Ch07.firstSecondIntegratedComplexExponentialV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:31:09.644922+00:00
-- url     : https://prove2.me/theorems/a1e09bdf-4b60-5ab8-8fbb-c1c6ee8dfc8d
-- title:
--   First and second integrated complex exponentials
-- statement:
--   For all complex c and real z, the oriented interval integrals of the exponential and of the triangularly weighted exponential satisfy the first and second compensated exponential identities, including at c=0.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.firstSecondIntegratedComplexExponentialV1 (c : ℂ) (z : ℝ) :
    c * (∫ x in (0:ℝ)..z, Complex.exp (c*(x:ℂ))) = Complex.exp (c*(z:ℂ)) - 1 ∧
    c^2 * (∫ x in (0:ℝ)..z, (↑(z-x):ℂ)*Complex.exp (c*(x:ℂ))) =
      Complex.exp (c*(z:ℂ)) - 1 - c*(z:ℂ) := by sorry
