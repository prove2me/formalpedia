-- Prove2me | Theorems.hex_4e.hex_e1.Thm_OlevskiiGram_realBlock_one_sub_quadraticForm
-- name    : OlevskiiGram.realBlock_one_sub_quadraticForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:47.138858+00:00
-- url     : https://prove2.me/theorems/4ee179b6-56bd-57ed-8cd8-a0165a0b0c04
-- title:
--   Olevskii Gram: real Block one sub quadratic Form
-- statement:
--   The Olevskii Gram construction uses the real Block one sub quadratic Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L47-L55
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L47-L55

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.realBlock_one_sub_quadraticForm
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (x : Sum n n → ℝ) :
    realQuadraticForm (1 - realBlockMatrix (complexReMatrix G) (complexImMatrix G)) x =
      complexQuadraticFormRe (1 - G)
        (fun i : n => (x (Sum.inl i) : ℂ) + Complex.I * (x (Sum.inr i) : ℂ)) := by sorry
