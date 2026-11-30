-- Prove2me | Theorems.hex_86.hex_38.Thm_IsAdmissiblePath_continuousOn_generator
-- name    : IsAdmissiblePath.continuousOn_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:12:55.45873+00:00
-- url     : https://prove2.me/theorems/86386144-351a-59de-927c-cf344196aaa9
-- title:
--   Is Admissible Path: continuous On generator
-- statement:
--   The generator is continuous in operator norm.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5881-L5891
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5881-L5891

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open IsAdmissiblePath
variable {b : ℝ} {U : ℝ → E →L[ℂ] E}

theorem IsAdmissiblePath.continuousOn_generator (hU : IsAdmissiblePath b U) :
    ContinuousOn (generator U b) (Icc 0 b) := by sorry
