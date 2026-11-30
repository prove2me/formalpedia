-- Prove2me | Theorems.hex_8b.hex_d3.Thm_integrableOn_ball_inv_norm
-- name    : integrableOn_ball_inv_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:51:11.734215+00:00
-- url     : https://prove2.me/theorems/8bd32535-21e8-5b09-a9a4-a6b57d28c636
-- title:
--   integrable On ball inv norm: integrable On ball inv norm
-- statement:
--   The integrable On ball inv norm construction uses the integrable On ball inv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5003-L5006
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5003-L5006

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integrableOn_ball_inv_norm (R : ℝ) :
    IntegrableOn (fun y : ℂ => ‖y‖⁻¹) (ball 0 R) := by sorry
