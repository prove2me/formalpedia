-- Prove2me | Theorems.hex_6d.hex_41.Thm_cutB_eq_one
-- name    : cutB_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:08:53.584151+00:00
-- url     : https://prove2.me/theorems/6d4156f9-a906-4d65-821f-8b27f859d5bd
-- title:
--   cut B eq one: cut B eq one
-- statement:
--   The cut B eq one construction uses the cut B eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7495-L7496
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7495-L7496

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem cutB_eq_one {t : ℝ} (ht : 0 < t) {z : ℂ} (h : 2 * t ≤ 1 - ‖z‖ ^ 2) : cutB t z = 1 := by sorry
