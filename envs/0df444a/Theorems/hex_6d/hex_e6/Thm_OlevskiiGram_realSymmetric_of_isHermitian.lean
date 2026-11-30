-- Prove2me | Theorems.hex_6d.hex_e6.Thm_OlevskiiGram_realSymmetric_of_isHermitian
-- name    : OlevskiiGram.realSymmetric_of_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:45.404955+00:00
-- url     : https://prove2.me/theorems/6de678f6-396b-4837-b0a1-de4713157291
-- title:
--   Olevskii Gram: real Symmetric of is Hermitian
-- statement:
--   A real Hermitian matrix is symmetric in entrywise real coordinates.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1258-L1264
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1258-L1264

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

theorem OlevskiiGram.realSymmetric_of_isHermitian
    {n : Type*} (A : Matrix n n ℝ) :
    A.IsHermitian → RealSymmetric A := by sorry
