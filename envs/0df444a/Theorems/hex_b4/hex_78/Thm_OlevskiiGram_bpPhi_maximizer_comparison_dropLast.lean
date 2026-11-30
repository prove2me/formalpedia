-- Prove2me | Theorems.hex_b4.hex_78.Thm_OlevskiiGram_bpPhi_maximizer_comparison_dropLast
-- name    : OlevskiiGram.bpPhi_maximizer_comparison_dropLast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:06:08.350147+00:00
-- url     : https://prove2.me/theorems/b4788179-c8b2-57dc-805f-0d2718ad41d8
-- title:
--   Olevskii Gram: bp Phi maximizer comparison drop Last
-- statement:
--   The maximizer comparison used in the Ball--Prodromou induction: a maximizer on
--   `C_m` dominates the zero-extension of any feasible point from `C_{m-1}`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L393-L403
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L393-L403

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

theorem OlevskiiGram.bpPhi_maximizer_comparison_dropLast
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) (s : ℕ → ℝ)
    {wCur : Fin (m + 1) → ℝ} {wPrev : Fin m → ℝ}
    (hmax : ∀ y : Fin (m + 1) → ℝ, y ∈ constraintPolytope u →
      weightedSquareSum (bpPhiWeights s m) y ≤
        weightedSquareSum (bpPhiWeights s m) wCur)
    (hPrev : wPrev ∈ constraintPolytope (dropLastConstraints u)) :
    weightedSquareSum (bpPhiWeights s m) (extendByZero wPrev) ≤
      weightedSquareSum (bpPhiWeights s m) wCur := by sorry
