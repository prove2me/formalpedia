-- Prove2me | Theorems.hex_63.hex_64.Thm_OlevskiiGram_isCompact_realUnitCube
-- name    : OlevskiiGram.isCompact_realUnitCube
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:17.348201+00:00
-- url     : https://prove2.me/theorems/6364c476-a529-5986-bfa6-b04e91771f6d
-- title:
--   Olevskii Gram: is Compact real Unit Cube
-- statement:
--   The coordinate cube `[-1,1]^d` is compact.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L958-L965
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L958-L965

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

theorem OlevskiiGram.isCompact_realUnitCube
    {d : Type*} [Fintype d] :
    IsCompact {q : d → ℝ | InRealUnitCube q} := by sorry
