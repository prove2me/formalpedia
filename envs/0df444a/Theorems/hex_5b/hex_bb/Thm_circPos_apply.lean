-- Prove2me | Theorems.hex_5b.hex_bb.Thm_circPos_apply
-- name    : circPos_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:38:12.41001+00:00
-- url     : https://prove2.me/theorems/5bbb3b3f-a662-55f6-ac0f-7dd2eda8d0aa
-- title:
--   circ Pos apply: circ Pos apply
-- statement:
--   The circ Pos apply construction uses the circ Pos apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8897-L8904
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8897-L8904

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem circPos_apply (g : CircFun) (n : ℕ) : circPos g n = circCoeff ((n : ℤ) + 1) g := by sorry
