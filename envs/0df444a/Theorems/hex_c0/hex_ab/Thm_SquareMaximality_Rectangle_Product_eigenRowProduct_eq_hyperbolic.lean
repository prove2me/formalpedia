-- Prove2me | Theorems.hex_c0.hex_ab.Thm_SquareMaximality_Rectangle_Product_eigenRowProduct_eq_hyperbolic
-- name    : SquareMaximality.Rectangle.Product.eigenRowProduct_eq_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:01:38.452505+00:00
-- url     : https://prove2.me/theorems/c0abace1-7c85-5f01-993d-17f703c5a95c
-- title:
--   Product: eigen Row Product eq hyperbolic
-- statement:
--   A complete row of path-frequency eigenvalues is the standard hyperbolic
--   factor.  This is the finite Chebyshev evaluation behind the rectangular
--   product formula.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L168-L215
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L168-L215

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.eigenRowProduct_eq_hyperbolic {a t j : ℕ} (ht : 0 < t) :
    eigenRowProduct a t j =
      2 * Real.sinh ((t : ℝ) * kernel ((j : ℝ) / (a : ℝ))) *
        Real.tanh (kernel ((j : ℝ) / (a : ℝ)) / 2) := by sorry
