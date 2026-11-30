-- Prove2me | Theorems.hex_55.hex_57.Thm_OlevskiiGram_hasPositivePartSupportFunction_of_posNegProjection
-- name    : OlevskiiGram.hasPositivePartSupportFunction_of_posNegProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:55:07.92113+00:00
-- url     : https://prove2.me/theorems/55572bd5-8c90-5f42-9a35-e4694dad07d5
-- title:
--   Olevskii Gram: has Positive Part Support Function of pos Neg Projection
-- statement:
--   Abstract positive/negative spectral-part criterion for the support-function
--   property.  The remaining spectral task is to provide `Apos`, `Aneg`, and
--   `Ppos` satisfying these hypotheses for a real symmetric matrix `A`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1542-L1569
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1542-L1569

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

theorem OlevskiiGram.hasPositivePartSupportFunction_of_posNegProjection
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Apos Aneg Ppos : Matrix n n ℝ)
    (hAeq : A = Apos - Aneg)
    (hAposSym : RealSymmetric Apos) (hAnegSym : RealSymmetric Aneg)
    (hAposPSD : RealPSD Apos) (hAnegPSD : RealPSD Aneg)
    (hPposSym : RealSymmetric Ppos)
    (hPposBetween : RealLoewnerBetweenZeroAndOne Ppos)
    (hApos_mul_Ppos : Apos * Ppos = Apos)
    (hAneg_mul_Ppos : Aneg * Ppos = 0) :
    HasPositivePartSupportFunction A Apos := by sorry
