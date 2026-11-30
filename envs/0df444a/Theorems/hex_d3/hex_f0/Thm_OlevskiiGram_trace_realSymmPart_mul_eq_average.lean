-- Prove2me | Theorems.hex_d3.hex_f0.Thm_OlevskiiGram_trace_realSymmPart_mul_eq_average
-- name    : OlevskiiGram.trace_realSymmPart_mul_eq_average
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:35:50.357326+00:00
-- url     : https://prove2.me/theorems/d3f04dbf-2da5-5a2a-87a1-d177fa46341c
-- title:
--   Olevskii Gram: trace real Symm Part mul eq average
-- statement:
--   The trace pairing with the symmetric part is the average of the two trace pairings.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1167-L1174
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1167-L1174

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

theorem OlevskiiGram.trace_realSymmPart_mul_eq_average
    {d : Type*} [Fintype d]
    (A T : Matrix d d ℝ) :
    (realSymmPart A * T).trace =
      ((A * T).trace + (A.transpose * T).trace) / 2 := by sorry
