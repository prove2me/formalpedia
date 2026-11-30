-- Prove2me | Theorems.hex_60.hex_14.Thm_ann_hasFDerivAt
-- name    : ann_hasFDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:23.171442+00:00
-- url     : https://prove2.me/theorems/6014d731-3649-557e-8476-7132365dfa72
-- title:
--   ann has FDeriv At: ann has FDeriv At
-- statement:
--   The ann has FDeriv At construction uses the ann has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2754-L2756
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2754-L2756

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

theorem ann_hasFDerivAt (hψ : IsHelmholtzOn k ψ (annulus a b)) {z : ℂ}
    (hz : z ∈ annulus a b) : HasFDerivAt ψ (fderiv ℝ ψ z) z := by sorry
