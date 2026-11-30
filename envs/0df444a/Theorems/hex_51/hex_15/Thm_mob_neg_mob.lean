-- Prove2me | Theorems.hex_51.hex_15.Thm_mob_neg_mob
-- name    : mob_neg_mob
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:04:58.900626+00:00
-- url     : https://prove2.me/theorems/51155181-ff7c-5727-ba3f-43d220c754c6
-- title:
--   mob neg mob: mob neg mob
-- statement:
--   The mob neg mob construction uses the mob neg mob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2217-L2228
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2217-L2228

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob (-a) (mob a z) = z := by sorry
