-- Prove2me | Theorems.hex_8f.hex_b3.Thm_mob_denom_ne_zero
-- name    : mob_denom_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:59:34.512135+00:00
-- url     : https://prove2.me/theorems/8fb3a17f-94b9-5c0d-9fe6-2c7977e4ec5a
-- title:
--   mob denom ne zero: mob denom ne zero
-- statement:
--   The mob denom ne zero construction uses the mob denom ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2176-L2185
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2176-L2185

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem mob_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - (starRingEnd ℂ) a * z ≠ 0 := by sorry
