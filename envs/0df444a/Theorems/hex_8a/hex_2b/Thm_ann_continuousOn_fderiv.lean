-- Prove2me | Theorems.hex_8a.hex_2b.Thm_ann_continuousOn_fderiv
-- name    : ann_continuousOn_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:21.154404+00:00
-- url     : https://prove2.me/theorems/8a2bfebd-4bf0-52ab-ae5a-6f667a2b1209
-- title:
--   ann continuous On fderiv: ann continuous On fderiv
-- statement:
--   The ann continuous On fderiv construction uses the ann continuous On fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2767-L2768
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2767-L2768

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

theorem ann_continuousOn_fderiv (hψ : IsHelmholtzOn k ψ (annulus a b)) :
    ContinuousOn (fderiv ℝ ψ) (annulus a b) := by sorry
