-- Prove2me | Theorems.hex_cc.hex_88.Thm_OlevskiiGram_parsevalFrame_active_norm_lower
-- name    : OlevskiiGram.parsevalFrame_active_norm_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:33.563545+00:00
-- url     : https://prove2.me/theorems/cc88ebd8-b200-5c3b-9ed9-d1e20b52abf3
-- title:
--   Olevskii Gram: parseval Frame active norm lower
-- statement:
--   The norm-lower step in Ball--Prodromou: a Parseval family and a point whose
--   active constraints span force `dim ≤ ‖x‖²`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L127-L152
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L127-L152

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

theorem OlevskiiGram.parsevalFrame_active_norm_lower
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (x : n → ℝ)
    (hspan : activeConstraintSpan u x = ⊤) :
    (Fintype.card n : ℝ) ≤ realDot x x := by sorry
