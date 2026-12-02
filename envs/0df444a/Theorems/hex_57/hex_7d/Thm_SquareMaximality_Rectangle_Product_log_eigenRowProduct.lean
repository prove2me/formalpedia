-- Prove2me | Theorems.hex_57.hex_7d.Thm_SquareMaximality_Rectangle_Product_log_eigenRowProduct
-- name    : SquareMaximality.Rectangle.Product.log_eigenRowProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:02:07.81816+00:00
-- url     : https://prove2.me/theorems/577d8fdf-1244-59f8-9a5c-d3ba8cda38e9
-- title:
--   Product: log eigen Row Product
-- statement:
--   Logarithmic form of the row evaluation.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L234-L261
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L234-L261

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.log_eigenRowProduct {a t j : ℕ} (ha : 0 < a) (ht : 0 < t)
    (hj : j ∈ Finset.Ico 1 a) :
    Real.log (eigenRowProduct a t j) =
      (t : ℝ) * kernel ((j : ℝ) / (a : ℝ)) +
        Real.log (1 - Real.exp
          (-2 * (t : ℝ) * kernel ((j : ℝ) / (a : ℝ)))) +
        Real.log (Real.tanh
          (kernel ((j : ℝ) / (a : ℝ)) / 2)) := by sorry
