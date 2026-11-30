-- Prove2me | Theorems.hex_8d.hex_af.Thm_helmholtz_exterior_eq_zero
-- name    : helmholtz_exterior_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:28.644961+00:00
-- url     : https://prove2.me/theorems/8daf7841-4ebc-5bc4-9bd7-5c136acb347b
-- title:
--   helmholtz exterior eq zero: helmholtz exterior eq zero
-- statement:
--   Rellich-type lemma: an exterior Helmholtz solution with square-integrable value and gradient
--   vanishes.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3464-L3587
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3464-L3587

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology

theorem helmholtz_exterior_eq_zero {k : ℝ} (hk : 0 < k) {R0 : ℝ} {w : ℂ → ℂ}
    (hw : IsHelmholtzOn k w {z | R0 < ‖z‖}) (hw2 : MemLp w 2) (hdw2 : MemLp (fderiv ℝ w) 2) :
    ∀ z : ℂ, R0 < ‖z‖ → w z = 0 := by sorry
