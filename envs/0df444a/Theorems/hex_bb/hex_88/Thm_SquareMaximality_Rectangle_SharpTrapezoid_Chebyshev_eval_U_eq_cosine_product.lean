-- Prove2me | Theorems.hex_bb.hex_88.Thm_SquareMaximality_Rectangle_SharpTrapezoid_Chebyshev_eval_U_eq_cosine_product
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.Chebyshev.eval_U_eq_cosine_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:21.792138+00:00
-- url     : https://prove2.me/theorems/bb88ecc9-b52a-5de8-998e-7d42aa9e6342
-- title:
--   Chebyshev: eval U eq cosine product
-- statement:
--   Factorization of the real Chebyshev polynomial of the second kind by
--   its `n` simple cosine roots.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L30-L54
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L30-L54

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
open SquareMaximality.Rectangle.SharpTrapezoid.Chebyshev
open Polynomial Polynomial.Chebyshev

theorem SquareMaximality.Rectangle.SharpTrapezoid.Chebyshev.eval_U_eq_cosine_product (n : ℕ) (x : ℝ) :
    (U ℝ n).eval x =
      2 ^ n * ∏ k ∈ Finset.range n,
        (x - Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by sorry
