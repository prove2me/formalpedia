-- Prove2me | Theorems.hex_60.hex_1a.Thm_OlevskiiGram_exists_bpPhiMaximizer
-- name    : OlevskiiGram.exists_bpPhiMaximizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:01:48.983419+00:00
-- url     : https://prove2.me/theorems/601ad9aa-0501-53f0-8c78-5f60bde7f097
-- title:
--   Olevskii Gram: exists bp Phi Maximizer
-- statement:
--   The active-constraint maximizer specialized to the Ball--Prodromou functional
--   on `Fin (m+1)`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L288-L307
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L288-L307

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

theorem OlevskiiGram.exists_bpPhiMaximizer
    {ι : Type*} [Fintype ι]
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (s : ℕ → ℝ)
    (hmono : ∀ i : ℕ, i < m → s m ≤ s i) :
    ∃ w : Fin (m + 1) → ℝ,
      w ∈ constraintPolytope u ∧
      (∀ y : Fin (m + 1) → ℝ, y ∈ constraintPolytope u →
        weightedSquareSum (bpPhiWeights s m) y ≤
          weightedSquareSum (bpPhiWeights s m) w) ∧
      activeConstraintSpan u w = ⊤ ∧
      ((m + 1 : ℕ) : ℝ) ≤ realDot w w := by sorry
