-- Prove2me | Theorems.hex_73.hex_02.Thm_OlevskiiGram_activeConstraint_stays_active_along_annihilating_direction
-- name    : OlevskiiGram.activeConstraint_stays_active_along_annihilating_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:44.853131+00:00
-- url     : https://prove2.me/theorems/730272fd-ff2e-5e2f-ac50-fa6b723627ff
-- title:
--   Olevskii Gram: active Constraint stays active along annihilating direction
-- statement:
--   Active constraints remain active along a direction annihilating them.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L230-L239
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L230-L239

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

theorem OlevskiiGram.activeConstraint_stays_active_along_annihilating_direction
    {n ι : Type*} [Fintype n]
    (a : ι → n → ℝ) (x h : n → ℝ)
    (hh : ∀ j, |realDot x (a j)| = 1 → realDot h (a j) = 0)
    {j : ι} (hj : |realDot x (a j)| = 1) (t : ℝ) :
    |realDot (x + t • h) (a j)| = 1 := by sorry
