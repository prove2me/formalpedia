-- Prove2me | Theorems.hex_cd.hex_71.Thm_OlevskiiGram_antitone_fin_nonpos_or_initial_nonneg_segment
-- name    : OlevskiiGram.antitone_fin_nonpos_or_initial_nonneg_segment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:27.503133+00:00
-- url     : https://prove2.me/theorems/cd715fa1-7647-523f-b26d-fb216cf9fca2
-- title:
--   Olevskii Gram: antitone fin nonpos or initial nonneg segment
-- statement:
--   A decreasing finite real sequence is either everywhere nonpositive, or its
--   nonnegative entries form a nonempty initial segment.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1168-L1203
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1168-L1203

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

theorem OlevskiiGram.antitone_fin_nonpos_or_initial_nonneg_segment
    {N : ℕ} (lam : Fin N → ℝ) (hanti : Antitone lam) :
    (∀ i : Fin N, lam i ≤ 0) ∨
      ∃ m : ℕ, ∃ hN : m + 1 ≤ N,
        (∀ r : Fin (m + 1), 0 ≤ lam (Fin.castLE hN r)) ∧
        (∀ i : Fin N, m + 1 ≤ (i : ℕ) → lam i ≤ 0) := by sorry
