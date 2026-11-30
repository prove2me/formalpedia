-- Prove2me | Theorems.hex_b5.hex_1e.Thm_continuous_logReg
-- name    : continuous_logReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:46.731251+00:00
-- url     : https://prove2.me/theorems/b51e807f-b9ae-54f0-9761-808ba2ac7c6b
-- title:
--   continuous log Reg: continuous log Reg
-- statement:
--   The continuous log Reg construction uses the continuous log Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5238-L5239
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5238-L5239

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem continuous_logReg {ε : ℝ} (hε : ε ≠ 0) : Continuous (logReg ε) := by sorry
