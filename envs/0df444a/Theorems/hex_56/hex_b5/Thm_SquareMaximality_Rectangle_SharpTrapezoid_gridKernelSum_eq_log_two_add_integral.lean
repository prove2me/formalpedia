-- Prove2me | Theorems.hex_56.hex_b5.Thm_SquareMaximality_Rectangle_SharpTrapezoid_gridKernelSum_eq_log_two_add_integral
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.gridKernelSum_eq_log_two_add_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:08:02.162778+00:00
-- url     : https://prove2.me/theorems/56b56619-07d3-5829-a4c1-118f73525284
-- title:
--   Sharp Trapezoid: grid Kernel Sum eq log two add integral
-- statement:
--   Apply the logarithmic-potential representation at every mesh point and
--   move the finite sum through the integral.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L661-L748
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L661-L748

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy

theorem SquareMaximality.Rectangle.SharpTrapezoid.gridKernelSum_eq_log_two_add_integral {a : ℕ} (ha : 0 < a) :
    gridKernelSum a = (a : ℝ) * Real.log 2 +
      ∫ y in (0 : ℝ)..1, gridPotentialSum a y := by sorry
