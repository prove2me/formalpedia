-- Prove2me | Theorems.hex_93.hex_c0.Thm_differentiableAt_mob
-- name    : differentiableAt_mob
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:37.127155+00:00
-- url     : https://prove2.me/theorems/93c0ccdd-ac83-50c0-b653-3a07c8696617
-- title:
--   differentiable At mob: differentiable At mob
-- statement:
--   The differentiable At mob construction uses the differentiable At mob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2249-L2250
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2249-L2250

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem differentiableAt_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (mob a) z := by sorry
