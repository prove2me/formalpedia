-- Prove2me | Theorems.hex_48.hex_cb.Thm_norm_apply_eq_of_mem_unitary
-- name    : norm_apply_eq_of_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:36:35.597761+00:00
-- url     : https://prove2.me/theorems/48cbfb04-72ca-4925-a5c7-dd30b4b1fd3b
-- title:
--   norm apply eq of mem unitary: norm apply eq of mem unitary
-- statement:
--   The norm apply eq of mem unitary construction uses the norm apply eq of mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8527-L8533
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8527-L8533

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

theorem norm_apply_eq_of_mem_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (y : E) :
    ‖U y‖ = ‖y‖ := by sorry
