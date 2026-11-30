-- Prove2me | Theorems.hex_50.hex_db.Thm_OlevskiiGram_positiveSemidefinite_trace_mul_nonneg
-- name    : OlevskiiGram.positiveSemidefinite_trace_mul_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:58.853912+00:00
-- url     : https://prove2.me/theorems/50dbf91c-8c1b-5bde-a9bb-0e439017a8d6
-- title:
--   Olevskii Gram: positive Semidefinite trace mul nonneg
-- statement:
--   The trace of a product of two real PSD matrices is nonnegative.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1411-L1426
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1411-L1426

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

theorem OlevskiiGram.positiveSemidefinite_trace_mul_nonneg
    {n : Type*} [Fintype n]
    (B C : Matrix n n ℝ) :
    RealSymmetric B → RealSymmetric C → RealPSD B → RealPSD C →
      0 ≤ (B * C).trace := by sorry
