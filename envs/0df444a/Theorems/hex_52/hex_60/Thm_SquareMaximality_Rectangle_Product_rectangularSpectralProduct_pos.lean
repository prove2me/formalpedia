-- Prove2me | Theorems.hex_52.hex_60.Thm_SquareMaximality_Rectangle_Product_rectangularSpectralProduct_pos
-- name    : SquareMaximality.Rectangle.Product.rectangularSpectralProduct_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:02:15.961859+00:00
-- url     : https://prove2.me/theorems/52609909-fb50-5d86-a16a-351756122d9e
-- title:
--   Product: rectangular Spectral Product pos
-- statement:
--   The Product construction uses the rectangular Spectral Product pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L263-L267
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L263-L267

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.rectangularSpectralProduct_pos {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    0 < rectangularSpectralProduct a t := by sorry
