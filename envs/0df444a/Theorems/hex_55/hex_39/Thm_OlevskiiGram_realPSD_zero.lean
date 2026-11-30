-- Prove2me | Theorems.hex_55.hex_39.Thm_OlevskiiGram_realPSD_zero
-- name    : OlevskiiGram.realPSD_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:51:48.470256+00:00
-- url     : https://prove2.me/theorems/55394a0a-2996-5382-a2f2-9174d4423922
-- title:
--   Olevskii Gram: real PSD zero
-- statement:
--   The zero matrix is real positive semidefinite.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1382-L1386
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1382-L1386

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

theorem OlevskiiGram.realPSD_zero
    {n : Type*} [Fintype n] :
    RealPSD (0 : Matrix n n ℝ) := by sorry
