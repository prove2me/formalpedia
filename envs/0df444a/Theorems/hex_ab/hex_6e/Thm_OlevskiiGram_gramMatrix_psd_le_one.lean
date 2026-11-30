-- Prove2me | Theorems.hex_ab.hex_6e.Thm_OlevskiiGram_gramMatrix_psd_le_one
-- name    : OlevskiiGram.gramMatrix_psd_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:13:24.857749+00:00
-- url     : https://prove2.me/theorems/ab6e925d-61cc-55ba-bcf1-7ee1b1809be1
-- title:
--   Olevskii Gram: gram Matrix psd le one
-- statement:
--   The Gram matrix with operator norm at most one satisfies the Hermitian and
--   Loewner-order hypotheses needed for the decomposition.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L106-L125
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L106-L125

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.gramMatrix_psd_le_one
    {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : Fin N → H) :
    matrixL2OperatorNormLE (gramMatrix z) 1 →
      ComplexHermitian (gramMatrix z) ∧
      ComplexLoewnerBetweenZeroAndOne (gramMatrix z) := by sorry
