-- Prove2me | Theorems.hex_92.hex_32.Thm_OlevskiiGram_realPSD_one
-- name    : OlevskiiGram.realPSD_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:51:52.527788+00:00
-- url     : https://prove2.me/theorems/9232abf6-4100-5803-8d18-762334d04839
-- title:
--   Olevskii Gram: real PSD one
-- statement:
--   The identity matrix is real positive semidefinite.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1389-L1401
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1389-L1401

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

theorem OlevskiiGram.realPSD_one
    {n : Type*} [Fintype n] [DecidableEq n] :
    RealPSD (1 : Matrix n n ℝ) := by sorry
