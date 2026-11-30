-- Prove2me | Theorems.hex_7f.hex_ba.Thm_OlevskiiGram_exists_constraint_not_annihilated_of_span
-- name    : OlevskiiGram.exists_constraint_not_annihilated_of_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:51.402183+00:00
-- url     : https://prove2.me/theorems/7fbac7b8-6787-577b-9166-71ddf66a208d
-- title:
--   Olevskii Gram: exists constraint not annihilated of span
-- statement:
--   Some spanning constraint has nonzero pairing with every nonzero direction.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L494-L517
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L494-L517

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

theorem OlevskiiGram.exists_constraint_not_annihilated_of_span
    {n ι : Type*} [Fintype n]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    {h : n → ℝ} (hhne : h ≠ 0) :
    ∃ j : ι, realDot h (a j) ≠ 0 := by sorry
