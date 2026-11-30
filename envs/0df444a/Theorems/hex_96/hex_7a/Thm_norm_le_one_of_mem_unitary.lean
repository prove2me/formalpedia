-- Prove2me | Theorems.hex_96.hex_7a.Thm_norm_le_one_of_mem_unitary
-- name    : norm_le_one_of_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:06:16.486917+00:00
-- url     : https://prove2.me/theorems/967a4402-dfd5-5399-a1b5-d62c14302c3c
-- title:
--   norm le one of mem unitary: norm le one of mem unitary
-- statement:
--   The norm le one of mem unitary construction uses the norm le one of mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3253-L3263
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3253-L3263

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem norm_le_one_of_mem_unitary {W : E →L[ℂ] E} (hW : W ∈ unitary (E →L[ℂ] E)) : ‖W‖ ≤ 1 := by sorry
