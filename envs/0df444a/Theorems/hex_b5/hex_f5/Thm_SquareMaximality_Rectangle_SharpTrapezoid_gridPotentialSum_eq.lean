-- Prove2me | Theorems.hex_b5.hex_f5.Thm_SquareMaximality_Rectangle_SharpTrapezoid_gridPotentialSum_eq
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.gridPotentialSum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:57.601188+00:00
-- url     : https://prove2.me/theorems/b5f5ec6a-a40f-5046-b42d-dc5501a87717
-- title:
--   Sharp Trapezoid: grid Potential Sum eq
-- statement:
--   The finite Chebyshev filter evaluated at the concrete kernel.  This is
--   the exact pointwise logarithmic correction, away from the null endpoint
--   `y = 0`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L545-L599
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L545-L599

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

theorem SquareMaximality.Rectangle.SharpTrapezoid.gridPotentialSum_eq {a : ℕ} (ha : 0 < a) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) :
    gridPotentialSum a y =
      (a : ℝ) * (kernel y - Real.log 2) +
        Real.log (1 - Real.exp ((-2 * kernel y) * (a : ℝ))) := by sorry
