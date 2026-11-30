-- Prove2me | Theorems.hex_b2.hex_42.Thm_OlevskiiGram_bp_induction_lhs_identity
-- name    : OlevskiiGram.bp_induction_lhs_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:06:47.375643+00:00
-- url     : https://prove2.me/theorems/b242d003-8805-5192-8360-350a1fb679b5
-- title:
--   Olevskii Gram: bp induction lhs identity
-- statement:
--   Algebraic identity behind the Ball--Prodromou induction step, left-hand side.
--   It rewrites the next weighted quadratic sum as the previous weights plus the
--   new spectral gap times the full squared norm.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L430-L446
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L430-L446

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

theorem OlevskiiGram.bp_induction_lhs_identity
    (s y : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (s i - s (m + 1)) * y i ^ 2) =
      (∑ i ∈ Finset.range m, (s i - s m) * y i ^ 2) +
        (s m - s (m + 1)) *
          (∑ i ∈ Finset.range (m + 1), y i ^ 2) := by sorry
