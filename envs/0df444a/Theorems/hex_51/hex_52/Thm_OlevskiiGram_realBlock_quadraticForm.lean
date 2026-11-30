-- Prove2me | Theorems.hex_51.hex_52.Thm_OlevskiiGram_realBlock_quadraticForm
-- name    : OlevskiiGram.realBlock_quadraticForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:42.947639+00:00
-- url     : https://prove2.me/theorems/5152afd7-0862-559d-976c-775cfb04365f
-- title:
--   Olevskii Gram: real Block quadratic Form
-- statement:
--   The Olevskii Gram construction uses the real Block quadratic Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L37-L45
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L37-L45

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.realBlock_quadraticForm
    {n : Type*} [Fintype n]
    (G : Matrix n n ℂ) (x : Sum n n → ℝ) :
    realQuadraticForm (realBlockMatrix (complexReMatrix G) (complexImMatrix G)) x =
      complexQuadraticFormRe G
        (fun i : n => (x (Sum.inl i) : ℂ) + Complex.I * (x (Sum.inr i) : ℂ)) := by sorry
