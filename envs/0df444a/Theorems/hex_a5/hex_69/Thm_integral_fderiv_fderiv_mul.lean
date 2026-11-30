-- Prove2me | Theorems.hex_a5.hex_69.Thm_integral_fderiv_fderiv_mul
-- name    : integral_fderiv_fderiv_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:16.764345+00:00
-- url     : https://prove2.me/theorems/a56999c9-48d0-4065-9c54-7910459a8e03
-- title:
--   integral fderiv fderiv mul: integral fderiv fderiv mul
-- statement:
--   Integration by parts twice in the direction `v`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3624-L3665
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3624-L3665

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_fderiv_fderiv_mul {w ψ : ℂ → ℂ} (hw : ContDiff ℝ 2 w) (hψ : ContDiff ℝ 2 ψ)
    (hwc : HasCompactSupport w) (v : ℂ) :
    ∫ x, fderiv ℝ (fderiv ℝ w) x v v * ψ x = ∫ x, w x * fderiv ℝ (fderiv ℝ ψ) x v v := by sorry
