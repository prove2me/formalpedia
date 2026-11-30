-- Prove2me | Theorems.hex_a5.hex_0b.Thm_OlevskiiGram_parsevalFrame_realDot_self
-- name    : OlevskiiGram.parsevalFrame_realDot_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:37.347474+00:00
-- url     : https://prove2.me/theorems/a50b3184-f261-54c0-803f-6e19103509de
-- title:
--   Olevskii Gram: parseval Frame real Dot self
-- statement:
--   Parseval identity for the squared norm expressed using `realDot`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L34-L58
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L34-L58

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

theorem OlevskiiGram.parsevalFrame_realDot_self
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (x : n → ℝ) :
    realDot x x = ∑ j, (realDot x (u j)) ^ 2 := by sorry
