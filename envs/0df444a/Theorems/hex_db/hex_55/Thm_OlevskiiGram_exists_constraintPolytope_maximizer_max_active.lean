-- Prove2me | Theorems.hex_db.hex_55.Thm_OlevskiiGram_exists_constraintPolytope_maximizer_max_active
-- name    : OlevskiiGram.exists_constraintPolytope_maximizer_max_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:48.365112+00:00
-- url     : https://prove2.me/theorems/db55e454-8b73-53de-8643-1a00b5e0c152
-- title:
--   Olevskii Gram: exists constraint Polytope maximizer max active
-- statement:
--   There is a maximizer whose number of active constraints is maximal.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L405-L434
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L405-L434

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

theorem OlevskiiGram.exists_constraintPolytope_maximizer_max_active
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hcont : Continuous Φ) :
    ∃ x₀ : n → ℝ,
      IsConstraintPolytopeMaximizer a Φ x₀ ∧
      ∀ x : n → ℝ,
        IsConstraintPolytopeMaximizer a Φ x →
          activeConstraintCount a x ≤ activeConstraintCount a x₀ := by sorry
