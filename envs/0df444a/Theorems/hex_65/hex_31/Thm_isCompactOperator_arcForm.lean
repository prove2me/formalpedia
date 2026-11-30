-- Prove2me | Theorems.hex_65.hex_31.Thm_isCompactOperator_arcForm
-- name    : isCompactOperator_arcForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:51.797161+00:00
-- url     : https://prove2.me/theorems/6531f7c2-ffae-5e8f-b2a4-99c693f6bd6a
-- title:
--   is Compact Operator arc Form: is Compact Operator arc Form
-- statement:
--   The is Compact Operator arc Form construction uses the is Compact Operator arc Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8562-L8577
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8562-L8577

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem isCompactOperator_arcForm {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((U - 1 : E →L[ℂ] E) : E → E)) (c : ℝ) :
    IsCompactOperator (arcForm U c : E → E) := by sorry
