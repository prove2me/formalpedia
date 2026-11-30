-- Prove2me | Theorems.hex_5d.hex_d7.Thm_mob_eq_zero_iff
-- name    : mob_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:40.999228+00:00
-- url     : https://prove2.me/theorems/5dd7c1f6-838a-5895-b0af-9333246dec26
-- title:
--   mob eq zero iff: mob eq zero iff
-- statement:
--   The mob eq zero iff construction uses the mob eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2252-L2261
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2252-L2261

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem mob_eq_zero_iff {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a z = 0 ↔ z = a := by sorry
