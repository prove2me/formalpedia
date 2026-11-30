-- Prove2me | Theorems.hex_bd.hex_fe.Thm_OlevskiiGram_hasPositivePartSupportFunction_of_realPSD
-- name    : OlevskiiGram.hasPositivePartSupportFunction_of_realPSD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:47.066133+00:00
-- url     : https://prove2.me/theorems/bdfe3814-0512-4a5a-9779-17fc2271e9f4
-- title:
--   Olevskii Gram: has Positive Part Support Function of real PSD
-- statement:
--   For a positive semidefinite test matrix, the support function over `0 ≤ G ≤ I`
--   is attained at `G = I`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1471-L1483
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1471-L1483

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

theorem OlevskiiGram.hasPositivePartSupportFunction_of_realPSD
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    RealSymmetric A → RealPSD A → HasPositivePartSupportFunction A A := by sorry
