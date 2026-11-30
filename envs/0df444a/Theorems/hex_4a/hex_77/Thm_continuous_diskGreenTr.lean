-- Prove2me | Theorems.hex_4a.hex_77.Thm_continuous_diskGreenTr
-- name    : continuous_diskGreenTr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:08:13.962427+00:00
-- url     : https://prove2.me/theorems/4a776892-1f63-54ca-b09a-1b0cb71dd945
-- title:
--   continuous disk Green Tr: continuous disk Green Tr
-- statement:
--   The continuous disk Green Tr construction uses the continuous disk Green Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6925-L6929
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6925-L6929

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem continuous_diskGreenTr {t : ℝ} (ht : 0 < t) :
    Continuous (Function.uncurry (diskGreenTr t)) := by sorry
