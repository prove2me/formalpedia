-- Prove2me | Theorems.hex_72.hex_bd.Thm_continuous_dirDeriv
-- name    : continuous_dirDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:09.161806+00:00
-- url     : https://prove2.me/theorems/72bd2ed5-09a4-5d2f-93bc-1dbfda551115
-- title:
--   continuous dir Deriv: continuous dir Deriv
-- statement:
--   The continuous dir Deriv construction uses the continuous dir Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5782-L5783
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5782-L5783

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}

theorem continuous_dirDeriv (hh : ContDiff ℝ 1 h) (v : ℂ) : Continuous (dirDeriv h v) := by sorry
