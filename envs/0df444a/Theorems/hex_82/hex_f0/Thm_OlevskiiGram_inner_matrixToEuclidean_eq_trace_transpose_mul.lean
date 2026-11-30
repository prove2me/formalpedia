-- Prove2me | Theorems.hex_82.hex_f0.Thm_OlevskiiGram_inner_matrixToEuclidean_eq_trace_transpose_mul
-- name    : OlevskiiGram.inner_matrixToEuclidean_eq_trace_transpose_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:45:38.322241+00:00
-- url     : https://prove2.me/theorems/82f07ff8-a903-5381-b603-b8e26fa2597f
-- title:
--   Olevskii Gram: inner matrix To Euclidean eq trace transpose mul
-- statement:
--   The Euclidean inner product of flattened matrices is the trace pairing.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1218-L1230
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1218-L1230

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

theorem OlevskiiGram.inner_matrixToEuclidean_eq_trace_transpose_mul
    {d : Type*} [Fintype d] [DecidableEq d]
    (A T : Matrix d d ℝ) :
    inner ℝ (matrixToEuclidean A) (matrixToEuclidean T) =
      (A.transpose * T).trace := by sorry
