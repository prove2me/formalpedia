-- Prove2me | Theorems.hex_6d.hex_20.Thm_OlevskiiGram_weightedSquareSum_bpPhiWeights_extendByZero
-- name    : OlevskiiGram.weightedSquareSum_bpPhiWeights_extendByZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:05:35.405222+00:00
-- url     : https://prove2.me/theorems/6d2060f1-5d97-5fcd-b78e-05b0e0104ad3
-- title:
--   Olevskii Gram: weighted Square Sum bp Phi Weights extend By Zero
-- statement:
--   The previous Ball--Prodromou functional evaluated on a zero-extension.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L344-L349
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L344-L349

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

theorem OlevskiiGram.weightedSquareSum_bpPhiWeights_extendByZero
    (s : ℕ → ℝ) (m : ℕ) (x : Fin m → ℝ) :
    weightedSquareSum (bpPhiWeights s m) (extendByZero x) =
      ∑ i : Fin m, (s i - s m) * x i ^ 2 := by sorry
