-- Prove2me | Theorems.hex_78.hex_b5.Thm_SquareMaximality_Rectangle_Product_Chebyshev_eval_U_eq_cosine_product
-- name    : SquareMaximality.Rectangle.Product.Chebyshev.eval_U_eq_cosine_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:01:38.629291+00:00
-- url     : https://prove2.me/theorems/78b5212d-8add-50ae-aead-a44e8cacff80
-- title:
--   Chebyshev: eval U eq cosine product
-- statement:
--   Factorization of `U_n` by its real cosine roots.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L31-L55
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L31-L55

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
open SquareMaximality.Rectangle.Product.Chebyshev
open Polynomial Polynomial.Chebyshev

theorem SquareMaximality.Rectangle.Product.Chebyshev.eval_U_eq_cosine_product (n : ℕ) (x : ℝ) :
    (U ℝ n).eval x =
      2 ^ n * ∏ k ∈ Finset.range n,
        (x - Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by sorry
