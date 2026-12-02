-- Prove2me | Theorems.hex_59.hex_f5.Thm_SquareMaximality_Rectangle_Spectral_rectangularSpectralCofactor
-- name    : SquareMaximality.Rectangle.Spectral.rectangularSpectralCofactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:31:39.526293+00:00
-- url     : https://prove2.me/theorems/59f58722-2ca2-5b50-b059-24466f9f4d30
-- title:
--   Spectral: rectangular Spectral Cofactor
-- statement:
--   The exact spectral cofactor input is constructed from the rectangular
--   Matrix--Tree interface; no additional spectral assumption remains.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L694-L705
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L694-L705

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

theorem SquareMaximality.Rectangle.Spectral.rectangularSpectralCofactor
    (hMatrixTree : RectangleCofactorInput) :
    ProductInputs.RectangularSpectralCofactorInput := by sorry
