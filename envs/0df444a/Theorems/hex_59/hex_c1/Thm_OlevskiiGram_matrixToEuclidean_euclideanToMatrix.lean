-- Prove2me | Theorems.hex_59.hex_c1.Thm_OlevskiiGram_matrixToEuclidean_euclideanToMatrix
-- name    : OlevskiiGram.matrixToEuclidean_euclideanToMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:34:57.074134+00:00
-- url     : https://prove2.me/theorems/59c1cef2-1e36-5d95-af14-a56f2cda6e63
-- title:
--   Olevskii Gram: matrix To Euclidean euclidean To Matrix
-- statement:
--   Unflattening and then flattening a Euclidean matrix-vector gives the original vector.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1133-L1137
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1133-L1137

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

theorem OlevskiiGram.matrixToEuclidean_euclideanToMatrix
    {d : Type*} (v : EuclideanSpace ℝ (d × d)) :
    matrixToEuclidean (euclideanToMatrix v) = v := by sorry
