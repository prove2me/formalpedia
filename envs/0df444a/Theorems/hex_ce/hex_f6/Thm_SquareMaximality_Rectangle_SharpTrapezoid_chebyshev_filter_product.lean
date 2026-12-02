-- Prove2me | Theorems.hex_ce.hex_f6.Thm_SquareMaximality_Rectangle_SharpTrapezoid_chebyshev_filter_product
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.chebyshev_filter_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:08:06.884201+00:00
-- url     : https://prove2.me/theorems/cef66992-cb2b-558b-b76e-03ed902effd4
-- title:
--   Sharp Trapezoid: chebyshev filter product
-- statement:
--   Algebraic form of the half-weighted trapezoidal filter.  It is the
--   finite Chebyshev product, and replaces any appeal to an unformalized Fourier
--   filter or uniform-convergence argument.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L86-L149
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L86-L149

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

theorem SquareMaximality.Rectangle.SharpTrapezoid.chebyshev_filter_product (n : ℕ) (z : ℝ) :
    (1 - Real.exp (-2 * z)) *
        ∏ k ∈ Finset.range n,
          (1 - 2 * Real.exp (-z) *
              Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) +
            Real.exp (-2 * z)) =
      1 - Real.exp (-2 * (((n : ℝ) + 1) * z)) := by sorry
