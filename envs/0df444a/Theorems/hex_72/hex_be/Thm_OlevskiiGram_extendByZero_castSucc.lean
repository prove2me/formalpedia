-- Prove2me | Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
-- name    : OlevskiiGram.extendByZero_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:47.988968+00:00
-- url     : https://prove2.me/theorems/72be7720-981c-51bd-b2eb-bb94fd9619d8
-- title:
--   Olevskii Gram: extend By Zero cast Succ
-- statement:
--   The Olevskii Gram construction uses the extend By Zero cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L334-L336
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L334-L336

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

theorem OlevskiiGram.extendByZero_castSucc {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    extendByZero x i.castSucc = x i := by sorry
