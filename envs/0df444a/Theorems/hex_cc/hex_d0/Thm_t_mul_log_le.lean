-- Prove2me | Theorems.hex_cc.hex_d0.Thm_t_mul_log_le
-- name    : t_mul_log_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:01.167127+00:00
-- url     : https://prove2.me/theorems/ccd0b6d8-559a-5b16-afaa-82395fd11954
-- title:
--   t mul log le: t mul log le
-- statement:
--   The t mul log le construction uses the t mul log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5008-L5015
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5008-L5015

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem t_mul_log_le {t R : ℝ} (ht : t ∈ Ioo 0 R) : |t * Real.log t| ≤ 1 + R * R := by sorry
