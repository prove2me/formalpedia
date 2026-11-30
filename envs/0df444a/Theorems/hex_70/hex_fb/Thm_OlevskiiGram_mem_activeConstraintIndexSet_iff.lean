-- Prove2me | Theorems.hex_70.hex_fb.Thm_OlevskiiGram_mem_activeConstraintIndexSet_iff
-- name    : OlevskiiGram.mem_activeConstraintIndexSet_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:30:00.848124+00:00
-- url     : https://prove2.me/theorems/70fbec9d-0c93-5ec1-a6a0-24107c7733ef
-- title:
--   Olevskii Gram: mem active Constraint Index Set iff
-- statement:
--   Membership in the finite active-index set is exactly activity of the constraint.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L45-L50
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L45-L50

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

theorem OlevskiiGram.mem_activeConstraintIndexSet_iff
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ) (j : ι) :
    j ∈ activeConstraintIndexSet a x ↔ |realDot x (a j)| = 1 := by sorry
