-- Prove2me | Theorems.hex_7b.hex_8b.Thm_OlevskiiGram_realPSD_cfc_of_nonneg_spectrum
-- name    : OlevskiiGram.realPSD_cfc_of_nonneg_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:18:17.748051+00:00
-- url     : https://prove2.me/theorems/7b8bf608-e480-5d58-bee2-367192dfa23e
-- title:
--   Olevskii Gram: real PSD cfc of nonneg spectrum
-- statement:
--   If a real function is nonnegative on the spectrum, its Hermitian matrix
--   functional calculus is positive semidefinite in the project's quadratic-form
--   sense.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1302-L1310
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1302-L1310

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

theorem OlevskiiGram.realPSD_cfc_of_nonneg_spectrum
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hSym : RealSymmetric A) (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) :
    RealPSD ((realSymmetric_isHermitian A hSym).cfc f) := by sorry
