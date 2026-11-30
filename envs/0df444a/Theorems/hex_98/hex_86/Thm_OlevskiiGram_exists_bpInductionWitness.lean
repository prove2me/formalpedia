-- Prove2me | Theorems.hex_98.hex_86.Thm_OlevskiiGram_exists_bpInductionWitness
-- name    : OlevskiiGram.exists_bpInductionWitness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:31.011348+00:00
-- url     : https://prove2.me/theorems/9886bc5f-0059-5056-83b2-53e360642f39
-- title:
--   Olevskii Gram: exists bp Induction Witness
-- statement:
--   Existential form of the Ball--Prodromou induction in diagonal coordinates.
--
--   For a decreasing sequence `s`, this constructs a feasible point satisfying the
--   induction inequality `(2)` from the TeX proof.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L580-L641
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L580-L641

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

theorem OlevskiiGram.exists_bpInductionWitness
    {ι : Type*} [Fintype ι] (m : ℕ)
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (s : ℕ → ℝ)
    (hanti : ∀ {i k : ℕ}, i ≤ k → s k ≤ s i) :
    ∃ w : Fin (m + 1) → ℝ,
      w ∈ constraintPolytope u ∧
      (∑ i : Fin (m + 1), (s i - s (m + 1))) ≤
        ∑ i : Fin (m + 1), (s i - s (m + 1)) * w i ^ 2 := by sorry
