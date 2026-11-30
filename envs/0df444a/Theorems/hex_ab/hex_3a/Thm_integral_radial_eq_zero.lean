-- Prove2me | Theorems.hex_ab.hex_3a.Thm_integral_radial_eq_zero
-- name    : integral_radial_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:53.186252+00:00
-- url     : https://prove2.me/theorems/ab3aada4-228a-5462-bf66-56526d72d732
-- title:
--   integral radial eq zero: integral radial eq zero
-- statement:
--   A radial weight integrates to zero against a function whose circle means vanish.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3144-L3195
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3144-L3195

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_radial_eq_zero {χ0 : ℝ → ℝ} (hχ : Continuous χ0) {ρ1 R : ℝ} (hρR : ρ1 < R)
    (hχ0 : ∀ r, ρ1 ≤ r → χ0 r = 0) {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 R))
    (hmean : ∀ ρ ∈ Ioo 0 R, angCoeff g 0 ρ = 0) :
    ∫ y, (χ0 ‖y‖ : ℂ) * g y = 0 := by sorry
