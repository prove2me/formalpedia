-- Prove2me | Theorems.hex_8e.hex_36.Thm_inverse_mul_sub
-- name    : inverse_mul_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:28:20.417792+00:00
-- url     : https://prove2.me/theorems/8e36aa18-5568-5f9e-995a-1ad52456960b
-- title:
--   inverse mul sub: inverse mul sub
-- statement:
--   The inverse mul sub construction uses the inverse mul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4534-L4535
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4534-L4535

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
omit [CompleteSpace E]

theorem inverse_mul_sub (hW : IsUnit (1 - W)) : Ring.inverse (1 - W) * (1 - W) = 1 := by sorry
