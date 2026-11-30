-- Prove2me | Theorems.hex_49.hex_00.Thm_OlevskiiGram_activeConstraint_sum_sq_eq_count
-- name    : OlevskiiGram.activeConstraint_sum_sq_eq_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:44.823665+00:00
-- url     : https://prove2.me/theorems/49004c56-0174-57e9-9353-02b60f3357cd
-- title:
--   Olevskii Gram: active Constraint sum sq eq count
-- statement:
--   On the active set, the squared frame coefficients sum to the active count.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L102-L121
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L102-L121

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram

theorem OlevskiiGram.activeConstraint_sum_sq_eq_count
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ) (x : n → ℝ) :
    (∑ j ∈ activeConstraintIndexSet u x, (realDot x (u j)) ^ 2) =
      (activeConstraintCount u x : ℝ) := by sorry
