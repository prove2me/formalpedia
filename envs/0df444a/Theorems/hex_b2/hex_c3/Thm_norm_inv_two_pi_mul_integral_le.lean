-- Prove2me | Theorems.hex_b2.hex_c3.Thm_norm_inv_two_pi_mul_integral_le
-- name    : norm_inv_two_pi_mul_integral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:06:30.159943+00:00
-- url     : https://prove2.me/theorems/b2c3c0d2-0837-4aef-ab4b-3974b9e48224
-- title:
--   norm inv two pi mul integral le: norm inv two pi mul integral le
-- statement:
--   `(2π)⁻¹ |∫₀^{2π} f| ≤ M` when `|f| ≤ M`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2093-L2100
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2093-L2100

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_inv_two_pi_mul_integral_le {f : ℝ → ℂ} {M : ℝ} (h : ∀ θ, ‖f θ‖ ≤ M) :
    ‖(2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ‖ ≤ M := by sorry
