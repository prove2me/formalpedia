-- Prove2me | Theorems.hex_70.hex_19.Thm_ann_contDiffOn_fderiv
-- name    : ann_contDiffOn_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:08:50.777138+00:00
-- url     : https://prove2.me/theorems/7019f975-906a-50ba-93fe-e0b7eec2366f
-- title:
--   ann cont Diff On fderiv: ann cont Diff On fderiv
-- statement:
--   The ann cont Diff On fderiv construction uses the ann cont Diff On fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2750-L2752
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2750-L2752

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}

theorem ann_contDiffOn_fderiv (hψ : IsHelmholtzOn k ψ (annulus a b)) :
    ContDiffOn ℝ 1 (fderiv ℝ ψ) (annulus a b) := by sorry
