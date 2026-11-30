-- Prove2me | Theorems.hex_ca.hex_fd.Thm_tendsto_gradReg
-- name    : tendsto_gradReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:18.154251+00:00
-- url     : https://prove2.me/theorems/cafd599a-8b03-507e-af90-f98aa0425193
-- title:
--   tendsto grad Reg: tendsto grad Reg
-- statement:
--   The tendsto grad Reg construction uses the tendsto grad Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5192-L5202
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5192-L5202

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem tendsto_gradReg (y : ℂ) :
    Tendsto (fun n : ℕ => gradReg (1 / (n + 1 : ℝ)) y) atTop (𝓝 (gradKer y)) := by sorry
