-- Prove2me | Theorems.hex_c3.hex_d7.Thm_SquareMaximality_Rectangle_SharpTrapezoid_integral_gridPotentialSum_eq
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.integral_gridPotentialSum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:58.707172+00:00
-- url     : https://prove2.me/theorems/c3d72418-a089-59e3-9dd8-eb313b2b2d7d
-- title:
--   Sharp Trapezoid: integral grid Potential Sum eq
-- statement:
--   Integrated form of the finite filter.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L602-L638
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L602-L638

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

theorem SquareMaximality.Rectangle.SharpTrapezoid.integral_gridPotentialSum_eq {a : ℕ} (ha : 0 < a) :
    (∫ y in (0 : ℝ)..1, gridPotentialSum a y) =
      (a : ℝ) * (kernelIntegral - Real.log 2) +
        (a : ℝ) *
          ∫ y in (0 : ℝ)..1,
            scaledCorrection (a : ℝ) (kernel y) := by sorry
