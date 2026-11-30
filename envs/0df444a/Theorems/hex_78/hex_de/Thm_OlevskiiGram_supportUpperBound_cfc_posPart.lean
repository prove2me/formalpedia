-- Prove2me | Theorems.hex_78.hex_de.Thm_OlevskiiGram_supportUpperBound_cfc_posPart
-- name    : OlevskiiGram.supportUpperBound_cfc_posPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:49.771412+00:00
-- url     : https://prove2.me/theorems/78dedaaf-14ee-573c-a1fa-2f0bc79d3b1b
-- title:
--   Olevskii Gram: support Upper Bound cfc pos Part
-- statement:
--   For a real symmetric matrix, Mathlib's CFC positive part gives the support
--   upper bound over the Loewner interval `0 ≤ G ≤ I`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1517-L1535
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1517-L1535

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

theorem OlevskiiGram.supportUpperBound_cfc_posPart
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hSym : RealSymmetric A) :
    ∀ G : Matrix n n ℝ,
      RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
        (A * G).trace ≤ (A⁺).trace := by sorry
