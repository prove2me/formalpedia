-- Prove2me | Theorems.hex_4a.hex_9f.Thm_norm_fderiv_cutB_le
-- name    : norm_fderiv_cutB_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:21.424766+00:00
-- url     : https://prove2.me/theorems/4a9f8ccd-773a-5e07-aea2-6cc68aa6cd8e
-- title:
--   norm fderiv cut B le: norm fderiv cut B le
-- statement:
--   The norm fderiv cut B le construction uses the norm fderiv cut B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7538-L7563
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7538-L7563

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem norm_fderiv_cutB_le {t : ℝ} (ht : 0 < t) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) (z : ℂ) :
    ‖fderiv ℝ (cutB t) z‖ ≤ C * (2 * ‖z‖ / t) := by sorry
