-- Prove2me | Theorems.hex_b0.hex_57.Thm_OlevskiiGram_ballProdromou_diagonal
-- name    : OlevskiiGram.ballProdromou_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:42.657402+00:00
-- url     : https://prove2.me/theorems/b0572a89-568a-54aa-823c-c9bf0906c1bf
-- title:
--   Olevskii Gram: ball Prodromou diagonal
-- statement:
--   Diagonal Ball--Prodromou theorem in coordinates.
--
--   This is the core of the paper's Ball--Prodromou proof after choosing an
--   orthonormal eigenbasis and setting the next eigenvalue to zero.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L649-L664
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L649-L664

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

theorem OlevskiiGram.ballProdromou_diagonal
    {ι : Type*} [Fintype ι] (m : ℕ)
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (s : ℕ → ℝ)
    (hanti : ∀ {i k : ℕ}, i ≤ k → s k ≤ s i)
    (hs_last : s (m + 1) = 0) :
    ∃ w : Fin (m + 1) → ℝ,
      w ∈ constraintPolytope u ∧
      (∑ i : Fin (m + 1), s i) ≤
        ∑ i : Fin (m + 1), s i * w i ^ 2 := by sorry
