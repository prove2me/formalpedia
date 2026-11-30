-- Prove2me | Theorems.hex_d3.hex_12.Thm_OlevskiiGram_realDot_self_fin_eq_sum_univ
-- name    : OlevskiiGram.realDot_self_fin_eq_sum_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:05:25.220078+00:00
-- url     : https://prove2.me/theorems/d312f6aa-a7cd-55b1-93a4-57c777e3275f
-- title:
--   Olevskii Gram: real Dot self fin eq sum univ
-- statement:
--   Coordinate form of `realDot x x` on `Fin n`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L310-L312
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L310-L312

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

theorem OlevskiiGram.realDot_self_fin_eq_sum_univ {n : ℕ} (x : Fin n → ℝ) :
    realDot x x = ∑ i : Fin n, x i ^ 2 := by sorry
