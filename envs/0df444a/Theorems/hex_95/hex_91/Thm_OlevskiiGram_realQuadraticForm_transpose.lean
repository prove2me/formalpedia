-- Prove2me | Theorems.hex_95.hex_91.Thm_OlevskiiGram_realQuadraticForm_transpose
-- name    : OlevskiiGram.realQuadraticForm_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:36:42.604432+00:00
-- url     : https://prove2.me/theorems/9591e838-b83e-5d47-8153-1289caff81f1
-- title:
--   Olevskii Gram: real Quadratic Form transpose
-- statement:
--   The quadratic form of a transpose agrees with the original quadratic form.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1186-L1196
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1186-L1196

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

theorem OlevskiiGram.realQuadraticForm_transpose
    {d : Type*} [Fintype d]
    (A : Matrix d d ℝ) (q : d → ℝ) :
    realQuadraticForm A.transpose q = realQuadraticForm A q := by sorry
