-- Prove2me | Theorems.hex_80.hex_47.Thm_hasDerivAt_mob
-- name    : hasDerivAt_mob
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:05:20.880251+00:00
-- url     : https://prove2.me/theorems/8047589e-79aa-5157-8aef-598c783f337d
-- title:
--   has Deriv At mob: has Deriv At mob
-- statement:
--   The has Deriv At mob construction uses the has Deriv At mob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2235-L2247
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2235-L2247

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem hasDerivAt_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2) z := by sorry
