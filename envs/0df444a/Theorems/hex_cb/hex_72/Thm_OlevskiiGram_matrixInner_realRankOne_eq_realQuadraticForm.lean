-- Prove2me | Theorems.hex_cb.hex_72.Thm_OlevskiiGram_matrixInner_realRankOne_eq_realQuadraticForm
-- name    : OlevskiiGram.matrixInner_realRankOne_eq_realQuadraticForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:03:29.297976+00:00
-- url     : https://prove2.me/theorems/cb72d067-0032-5e06-9b15-88a96f9b4edd
-- title:
--   Olevskii Gram: matrix Inner real Rank One eq real Quadratic Form
-- statement:
--   The Frobenius support value of a rank-one cube matrix is the associated
--   quadratic form.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L914-L931
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L914-L931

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

theorem OlevskiiGram.matrixInner_realRankOne_eq_realQuadraticForm
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (q : n → ℝ) :
    letI := Matrix.toMatrixInnerProductSpace
      (1 : Matrix n n ℝ) Matrix.PosSemidef.one
    inner ℝ A (realRankOne q) = realQuadraticForm A q := by sorry
