-- Prove2me | Theorems.hex_d5.hex_17.Thm_continuous_gradReg
-- name    : continuous_gradReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:44:34.271517+00:00
-- url     : https://prove2.me/theorems/d5175e77-1126-5baf-8b6e-a776ae28a092
-- title:
--   continuous grad Reg: continuous grad Reg
-- statement:
--   The continuous grad Reg construction uses the continuous grad Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5133-L5137
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5133-L5137

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem continuous_gradReg {ε : ℝ} (hε : ε ≠ 0) : Continuous (gradReg ε) := by sorry
