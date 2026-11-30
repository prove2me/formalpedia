-- Prove2me | Theorems.hex_ae.hex_b5.Thm_projE0_apply
-- name    : projE0_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:40:30.090671+00:00
-- url     : https://prove2.me/theorems/aeb550e6-a046-5042-a222-65ab97f19ac3
-- title:
--   proj E0 apply: proj E0 apply
-- statement:
--   The proj E0 apply construction uses the proj E0 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L137-L143
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L137-L143

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal

theorem projE0_apply (v : L2N) (n : ℕ) : projE0 v n = if n = 0 then v 0 else 0 := by sorry
