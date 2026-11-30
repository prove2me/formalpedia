-- Prove2me | Theorems.hex_6c.hex_28.Thm_OlevskiiGram_activeEndpointWithMoreActiveConstraints
-- name    : OlevskiiGram.activeEndpointWithMoreActiveConstraints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:48.493671+00:00
-- url     : https://prove2.me/theorems/6c28e04e-220a-543a-a965-c2a343e897cc
-- title:
--   Olevskii Gram: active Endpoint With More Active Constraints
-- statement:
--   The endpoint construction implies the active-count increase used downstream.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L715-L742
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L715-L742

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

theorem OlevskiiGram.activeEndpointWithMoreActiveConstraints
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (x₀ : n → ℝ) :
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    (δ : ℝ) →
    0 < δ →
    (∀ t : ℝ, |t| ≤ δ → x₀ + t • h ∈ constraintPolytope a) →
    ∃ (xPlus xMinus : n → ℝ) (c d : ℝ),
      xPlus ∈ constraintPolytope a ∧
      xMinus ∈ constraintPolytope a ∧
      0 < c ∧
      0 < d ∧
      c + d = 1 ∧
      x₀ = c • xPlus + d • xMinus ∧
      activeConstraintCount a x₀ < activeConstraintCount a xPlus := by sorry
