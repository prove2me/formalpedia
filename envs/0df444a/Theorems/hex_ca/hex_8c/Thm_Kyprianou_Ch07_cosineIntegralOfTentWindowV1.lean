-- Prove2me | Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
-- name    : Kyprianou.Ch07.cosineIntegralOfTentWindowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:33:23.73427+00:00
-- url     : https://prove2.me/theorems/ca8ca113-7ff6-5703-a491-761faa611f63
-- title:
--   Exact cosine transform of a compact triangular window
-- statement:
--   For a nonnegative parameter a, the cosine transform of the triangular weight a−|t| on [−a,a] is a² at zero and is 2(1−cos(ax))/x² elsewhere.
-- source:
--   Chung and Fuchs (1951), triangular spectral test for random-walk recurrence; Kyprianou (2006), Theorem 7.4, supporting calculation.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.cosineIntegralOfTentWindowV1 (a x : ℝ) (ha : 0 ≤ a) :
    (∫ t in Icc (-a) a, (a - |t|) * Real.cos (t*x)) =
      if x = 0 then a^2 else 2*(1-Real.cos (a*x))/x^2 := by
  sorry
