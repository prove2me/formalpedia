-- Prove2me | Theorems.hex_ac.hex_7f.Thm_measurable_helmDiv
-- name    : measurable_helmDiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:11.183546+00:00
-- url     : https://prove2.me/theorems/ac7f2769-d98a-4984-9b88-8ae05009065b
-- title:
--   measurable helm Div: measurable helm Div
-- statement:
--   The measurable helm Div construction uses the measurable helm Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4089-L4092
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4089-L4092

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem measurable_helmDiv {k : ℝ} {F : ℂ → ℂ} (hF : Continuous F) :
    Measurable (helmDiv k F) := by sorry
