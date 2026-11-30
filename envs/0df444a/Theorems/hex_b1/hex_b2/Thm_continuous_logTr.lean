-- Prove2me | Theorems.hex_b1.hex_b2.Thm_continuous_logTr
-- name    : continuous_logTr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:16.765799+00:00
-- url     : https://prove2.me/theorems/b1b2a214-d86f-54c0-9e6f-ecd373c1c872
-- title:
--   continuous log Tr: continuous log Tr
-- statement:
--   The continuous log Tr construction uses the continuous log Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6921-L6923
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6921-L6923

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem continuous_logTr {t : ℝ} (ht : 0 < t) : Continuous (logTr t) := by sorry
