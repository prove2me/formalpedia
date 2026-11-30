-- Prove2me | Theorems.hex_9b.hex_ff.Thm_ann_hasFDerivAt_fderiv
-- name    : ann_hasFDerivAt_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:20.530992+00:00
-- url     : https://prove2.me/theorems/9bff6e4c-275e-5f7e-ab74-8387af9f71e1
-- title:
--   ann has FDeriv At fderiv: ann has FDeriv At fderiv
-- statement:
--   The ann has FDeriv At fderiv construction uses the ann has FDeriv At fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2758-L2762
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2758-L2762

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

theorem ann_hasFDerivAt_fderiv (hψ : IsHelmholtzOn k ψ (annulus a b)) {z : ℂ}
    (hz : z ∈ annulus a b) :
    HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z) z := by sorry
