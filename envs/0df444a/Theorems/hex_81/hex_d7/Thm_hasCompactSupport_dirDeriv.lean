-- Prove2me | Theorems.hex_81.hex_d7.Thm_hasCompactSupport_dirDeriv
-- name    : hasCompactSupport_dirDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:09.136169+00:00
-- url     : https://prove2.me/theorems/81d7f4e7-e7f1-5463-89aa-c5a2bed11c04
-- title:
--   has Compact Support dir Deriv: has Compact Support dir Deriv
-- statement:
--   The has Compact Support dir Deriv construction uses the has Compact Support dir Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5785-L5786
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5785-L5786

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

theorem hasCompactSupport_dirDeriv (hc : HasCompactSupport h) (v : ℂ) :
    HasCompactSupport (dirDeriv h v) := by sorry
