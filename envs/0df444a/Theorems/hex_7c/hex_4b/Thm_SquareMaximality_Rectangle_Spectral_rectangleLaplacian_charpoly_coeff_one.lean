-- Prove2me | Theorems.hex_7c.hex_4b.Thm_SquareMaximality_Rectangle_Spectral_rectangleLaplacian_charpoly_coeff_one
-- name    : SquareMaximality.Rectangle.Spectral.rectangleLaplacian_charpoly_coeff_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:31:43.151258+00:00
-- url     : https://prove2.me/theorems/7c4b9e99-a9de-5c9a-9220-7206a87a6877
-- title:
--   Spectral: rectangle Laplacian charpoly coeff one
-- statement:
--   The Spectral construction uses the rectangle Laplacian charpoly coeff one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L524-L535
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L524-L535

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable

theorem SquareMaximality.Rectangle.Spectral.rectangleLaplacian_charpoly_coeff_one {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    ((pathGraph a □ pathGraph t).lapMatrix ℝ).charpoly.coeff 1 =
      (-1 : ℝ) ^ (a * t - 1) *
        (zeroRowProduct t * ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j) := by sorry
