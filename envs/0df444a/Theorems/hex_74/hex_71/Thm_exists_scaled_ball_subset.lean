-- Prove2me | Theorems.hex_74.hex_71.Thm_exists_scaled_ball_subset
-- name    : exists_scaled_ball_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:26.129221+00:00
-- url     : https://prove2.me/theorems/7471bf76-5b5e-57d5-8176-6fcb90c5c98b
-- title:
--   exists scaled ball subset: exists scaled ball subset
-- statement:
--   The exists scaled ball subset construction uses the exists scaled ball subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7420-L7425
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7420-L7425

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem exists_scaled_ball_subset {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hDU : closedBall (0 : ℂ) r ⊆ U) : ∃ R0 > 1, ball (0 : ℂ) (r * R0) ⊆ U := by sorry
