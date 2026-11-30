-- Prove2me | Theorems.hex_cc.hex_01.Thm_OlevskiiGram_activeEndpointContradiction
-- name    : OlevskiiGram.activeEndpointContradiction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:20:16.99711+00:00
-- url     : https://prove2.me/theorems/cc01729c-ca27-5ce8-a17f-166d558a2f91
-- title:
--   Olevskii Gram: active Endpoint Contradiction
-- statement:
--   Endpoint contradiction after proving the endpoint maximizer fact from convexity.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L747-L773
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L747-L773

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

theorem OlevskiiGram.activeEndpointContradiction
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ)
    (x₀ : n → ℝ) :
    IsConstraintPolytopeMaximizer a Φ x₀ →
    (∀ x : n → ℝ,
      IsConstraintPolytopeMaximizer a Φ x →
        activeConstraintCount a x ≤ activeConstraintCount a x₀) →
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    (δ : ℝ) →
    0 < δ →
    (∀ t : ℝ, |t| ≤ δ → x₀ + t • h ∈ constraintPolytope a) →
    False := by sorry
