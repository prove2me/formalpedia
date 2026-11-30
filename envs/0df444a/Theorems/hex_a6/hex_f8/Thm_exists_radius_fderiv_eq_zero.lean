-- Prove2me | Theorems.hex_a6.hex_f8.Thm_exists_radius_fderiv_eq_zero
-- name    : exists_radius_fderiv_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:57.69907+00:00
-- url     : https://prove2.me/theorems/a6f8dfa9-8435-57ff-b2a1-0c6562bccd28
-- title:
--   exists radius fderiv eq zero: exists radius fderiv eq zero
-- statement:
--   The exists radius fderiv eq zero construction uses the exists radius fderiv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5460-L5472
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5460-L5472

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem exists_radius_fderiv_eq_zero {h : ℂ → ℝ} (hc : HasCompactSupport h) (w : ℂ) :
    ∃ R > 0, ∀ y : ℂ, R < ‖y‖ → fderiv ℝ h (w - y) = 0 ∧ h (w - y) = 0 := by sorry
