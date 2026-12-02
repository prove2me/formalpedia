-- Prove2me | Theorems.hex_a5.hex_3e.Thm_SquareMaximality_Rectangle_Product_log_rectangularSpectralProduct
-- name    : SquareMaximality.Rectangle.Product.log_rectangularSpectralProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:02:07.555954+00:00
-- url     : https://prove2.me/theorems/a53eda14-25f9-54fe-8411-6307e12a8795
-- title:
--   Product: log rectangular Spectral Product
-- statement:
--   Exact spectral-to-hyperbolic logarithmic reduction.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L270-L299
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L270-L299

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.log_rectangularSpectralProduct {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    Real.log (rectangularSpectralProduct a t) =
      Concrete.logProduct spectralBase a t := by sorry
