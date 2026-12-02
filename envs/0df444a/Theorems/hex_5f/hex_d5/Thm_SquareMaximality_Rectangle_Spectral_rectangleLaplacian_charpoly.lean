-- Prove2me | Theorems.hex_5f.hex_d5.Thm_SquareMaximality_Rectangle_Spectral_rectangleLaplacian_charpoly
-- name    : SquareMaximality.Rectangle.Spectral.rectangleLaplacian_charpoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:31:39.583138+00:00
-- url     : https://prove2.me/theorems/5fd5c018-b76f-5492-ae9a-6c4d2455fa7f
-- title:
--   Spectral: rectangle Laplacian charpoly
-- statement:
--   Characteristic polynomial of the rectangular Laplacian, with every
--   frequency displayed explicitly.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L434-L442
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L434-L442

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

theorem SquareMaximality.Rectangle.Spectral.rectangleLaplacian_charpoly {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    ((pathGraph a □ pathGraph t).lapMatrix ℝ).charpoly =
      ∏ jk : Fin a × Fin t,
        (Polynomial.X - Polynomial.C (eigenvalue a t jk.1 jk.2)) := by sorry
