-- Prove2me | Theorems.hex_94.hex_77.Thm_bessel_energy_deriv_ge
-- name    : bessel_energy_deriv_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:08.273203+00:00
-- url     : https://prove2.me/theorems/94775a79-f5a4-5c42-a41e-2e779cadcdf9
-- title:
--   bessel energy deriv ge: bessel energy deriv ge
-- statement:
--   The energy derivative controls the energy.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3292-L3309
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3292-L3309

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology

theorem bessel_energy_deriv_ge {k r : ℝ} (hk : 0 < k) (hr : 0 < r) {n : ℤ} (F g : ℂ) :
    -(|(n : ℝ) ^ 2 - 1 / 4| / k / r ^ 2) * (r * (‖g‖ ^ 2 + k ^ 2 * ‖F‖ ^ 2)) ≤
      (((n : ℝ) ^ 2 - 1 / 4) / r * (star F * g + star g * F)).re := by sorry
