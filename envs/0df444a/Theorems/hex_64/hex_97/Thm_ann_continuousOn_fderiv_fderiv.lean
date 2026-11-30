-- Prove2me | Theorems.hex_64.hex_97.Thm_ann_continuousOn_fderiv_fderiv
-- name    : ann_continuousOn_fderiv_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:26.066409+00:00
-- url     : https://prove2.me/theorems/64972781-e65c-5d7e-950b-6dee052a02d3
-- title:
--   ann continuous On fderiv fderiv: ann continuous On fderiv fderiv
-- statement:
--   The ann continuous On fderiv fderiv construction uses the ann continuous On fderiv fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2770-L2772
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2770-L2772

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

theorem ann_continuousOn_fderiv_fderiv (hψ : IsHelmholtzOn k ψ (annulus a b)) :
    ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) (annulus a b) := by sorry
