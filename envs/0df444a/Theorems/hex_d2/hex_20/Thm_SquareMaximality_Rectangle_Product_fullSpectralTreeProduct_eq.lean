-- Prove2me | Theorems.hex_d2.hex_20.Thm_SquareMaximality_Rectangle_Product_fullSpectralTreeProduct_eq
-- name    : SquareMaximality.Rectangle.Product.fullSpectralTreeProduct_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:01:55.498828+00:00
-- url     : https://prove2.me/theorems/d220b207-4640-5558-8b05-77c11992a365
-- title:
--   Product: full Spectral Tree Product eq
-- statement:
--   Hence the grouped full spectral product reduces to the cancelled form
--   used by `rectangularSpectralProduct`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L135-L141
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L135-L141

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.fullSpectralTreeProduct_eq {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    fullSpectralTreeProduct a t = rectangularSpectralProduct a t := by sorry
