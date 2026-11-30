-- Prove2me | Theorems.hex_b7.hex_fa.Thm_OlevskiiGram_constraintPolytope_isBounded
-- name    : OlevskiiGram.constraintPolytope_isBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:03:40.913811+00:00
-- url     : https://prove2.me/theorems/b7fa4889-e497-5a0a-938d-4259a303cce1
-- title:
--   Olevskii Gram: constraint Polytope is Bounded
-- statement:
--   Under the spanning hypothesis, the constraint polytope is bounded.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L344-L364
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L344-L364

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

theorem OlevskiiGram.constraintPolytope_isBounded
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤) :
    Bornology.IsBounded (constraintPolytope a) := by sorry
