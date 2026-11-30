-- Prove2me | Theorems.hex_69.hex_a5.Thm_OlevskiiGram_trace_mul_eq_trace_transpose_mul_of_realSymmetric_right
-- name    : OlevskiiGram.trace_mul_eq_trace_transpose_mul_of_realSymmetric_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:34:59.683149+00:00
-- url     : https://prove2.me/theorems/69a5f511-8737-5921-83ba-cf1103038520
-- title:
--   Olevskii Gram: trace mul eq trace transpose mul of real Symmetric right
-- statement:
--   Against a symmetric right factor, `A` and `Aᵀ` have the same trace pairing.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1154-L1164
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1154-L1164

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

theorem OlevskiiGram.trace_mul_eq_trace_transpose_mul_of_realSymmetric_right
    {d : Type*} [Fintype d]
    (A T : Matrix d d ℝ) (hT : RealSymmetric T) :
    (A * T).trace = (A.transpose * T).trace := by sorry
