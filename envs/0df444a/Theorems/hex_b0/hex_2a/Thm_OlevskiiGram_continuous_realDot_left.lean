-- Prove2me | Theorems.hex_b0.hex_2a.Thm_OlevskiiGram_continuous_realDot_left
-- name    : OlevskiiGram.continuous_realDot_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:55:25.357146+00:00
-- url     : https://prove2.me/theorems/b02a08ff-d486-5062-a972-f3e8b0114aa0
-- title:
--   Olevskii Gram: continuous real Dot left
-- statement:
--   Continuity of the finite real dot product as a function of its first argument.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L166-L169
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L166-L169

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

theorem OlevskiiGram.continuous_realDot_left {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    Continuous fun x : ι → ℝ => realDot x y := by sorry
