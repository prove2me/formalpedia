-- Prove2me | Theorems.hex_8b.hex_a7.Thm_abs_gradInner_le
-- name    : abs_gradInner_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:42.460133+00:00
-- url     : https://prove2.me/theorems/8ba70c2b-dde2-55e8-89c0-36d8e5d6092c
-- title:
--   abs grad Inner le: abs grad Inner le
-- statement:
--   The abs grad Inner le construction uses the abs grad Inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8064-L8074
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8064-L8074

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem abs_gradInner_le (L M : ℂ →L[ℝ] ℝ) : |gradInner L M| ≤ 2 * (‖L‖ * ‖M‖) := by sorry
