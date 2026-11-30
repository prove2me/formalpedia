-- Prove2me | Theorems.hex_8b.hex_04.Thm_circCoeff_apply
-- name    : circCoeff_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:38:35.58534+00:00
-- url     : https://prove2.me/theorems/8b0400fc-88a1-587e-8807-6b77ec2ccd84
-- title:
--   circ Coeff apply: circ Coeff apply
-- statement:
--   The circ Coeff apply construction uses the circ Coeff apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8890-L8895
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8890-L8895

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem circCoeff_apply (j : ℤ) (g : CircFun) : circCoeff j g = fourierCoeff g j := by sorry
