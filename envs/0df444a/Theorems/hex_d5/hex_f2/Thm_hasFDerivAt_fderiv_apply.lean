-- Prove2me | Theorems.hex_d5.hex_f2.Thm_hasFDerivAt_fderiv_apply
-- name    : hasFDerivAt_fderiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:08:40.323142+00:00
-- url     : https://prove2.me/theorems/d5f2df4d-4ff5-55d1-b41e-b7ce33e3c046
-- title:
--   has FDeriv At fderiv apply: has FDeriv At fderiv apply
-- statement:
--   The has FDeriv At fderiv apply construction uses the has FDeriv At fderiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7645-L7649
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7645-L7649

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem hasFDerivAt_fderiv_apply {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by sorry
