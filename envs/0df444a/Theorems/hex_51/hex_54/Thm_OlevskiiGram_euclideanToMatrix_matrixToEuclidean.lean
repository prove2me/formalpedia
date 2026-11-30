-- Prove2me | Theorems.hex_51.hex_54.Thm_OlevskiiGram_euclideanToMatrix_matrixToEuclidean
-- name    : OlevskiiGram.euclideanToMatrix_matrixToEuclidean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:08:24.321788+00:00
-- url     : https://prove2.me/theorems/5154756d-122c-56be-8d74-1d10148850c9
-- title:
--   Olevskii Gram: euclidean To Matrix matrix To Euclidean
-- statement:
--   Flattening and then unflattening a matrix gives the original matrix.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1126-L1130
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1126-L1130

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram

theorem OlevskiiGram.euclideanToMatrix_matrixToEuclidean
    {d : Type*} (A : Matrix d d ℝ) :
    euclideanToMatrix (matrixToEuclidean A) = A := by sorry
