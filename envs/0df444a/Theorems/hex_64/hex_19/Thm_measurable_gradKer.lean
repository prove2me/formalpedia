-- Prove2me | Theorems.hex_64.hex_19.Thm_measurable_gradKer
-- name    : measurable_gradKer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:12:25.187189+00:00
-- url     : https://prove2.me/theorems/64197066-912b-53a3-a781-3b22ace782eb
-- title:
--   measurable grad Ker: measurable grad Ker
-- statement:
--   The measurable grad Ker construction uses the measurable grad Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5139-L5141
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5139-L5141

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem measurable_gradKer : Measurable gradKer := by sorry
