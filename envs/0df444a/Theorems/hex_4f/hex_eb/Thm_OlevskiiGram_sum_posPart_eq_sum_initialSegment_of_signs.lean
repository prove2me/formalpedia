-- Prove2me | Theorems.hex_4f.hex_eb.Thm_OlevskiiGram_sum_posPart_eq_sum_initialSegment_of_signs
-- name    : OlevskiiGram.sum_posPart_eq_sum_initialSegment_of_signs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:54:04.762175+00:00
-- url     : https://prove2.me/theorems/4feb8a9c-76df-56fe-8563-fe263f0be922
-- title:
--   Olevskii Gram: sum pos Part eq sum initial Segment of signs
-- statement:
--   For a finite sequence, if an initial block is nonnegative and the remaining tail
--   is nonpositive, then the sum of positive parts is the sum over the initial
--   block.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1117-L1162
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1117-L1162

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

theorem OlevskiiGram.sum_posPart_eq_sum_initialSegment_of_signs
    {N m : ℕ} (hN : m + 1 ≤ N) (lam : Fin N → ℝ)
    (hpos : ∀ r : Fin (m + 1), 0 ≤ lam (Fin.castLE hN r))
    (hnonpos : ∀ i : Fin N, m + 1 ≤ (i : ℕ) → lam i ≤ 0) :
    (∑ i : Fin N, (lam i)⁺) =
      ∑ r : Fin (m + 1), lam (Fin.castLE hN r) := by sorry
