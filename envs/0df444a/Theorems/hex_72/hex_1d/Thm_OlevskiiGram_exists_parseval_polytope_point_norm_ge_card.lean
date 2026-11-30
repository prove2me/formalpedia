-- Prove2me | Theorems.hex_72.hex_1d.Thm_OlevskiiGram_exists_parseval_polytope_point_norm_ge_card
-- name    : OlevskiiGram.exists_parseval_polytope_point_norm_ge_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:01.959787+00:00
-- url     : https://prove2.me/theorems/721d74c8-5154-5308-aff1-1c13c511a028
-- title:
--   Olevskii Gram: exists parseval polytope point norm ge card
-- statement:
--   Existence form of the Ball--Prodromou norm-lower step.  This is obtained from
--   the active-constraint maximizer already proved in `RealConvex.lean`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L158-L175
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L158-L175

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

theorem OlevskiiGram.exists_parseval_polytope_point_norm_ge_card
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i) :
    ∃ w : n → ℝ,
      (∀ j, |realDot w (u j)| ≤ 1) ∧
      (Fintype.card n : ℝ) ≤ realDot w w := by sorry
