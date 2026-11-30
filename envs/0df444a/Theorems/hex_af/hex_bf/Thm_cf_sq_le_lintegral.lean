-- Prove2me | Theorems.hex_af.hex_bf.Thm_cf_sq_le_lintegral
-- name    : cf_sq_le_lintegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:13.198297+00:00
-- url     : https://prove2.me/theorems/afbf5926-44c7-5ba2-8fd3-60d4441f4973
-- title:
--   cf sq le lintegral: cf sq le lintegral
-- statement:
--   A Fourier coefficient is bounded by the `L²` norm on a period.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3407-L3426
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3407-L3426

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology

theorem cf_sq_le_lintegral {h : ℝ → ℂ} (hc : Continuous h) (hp : Function.Periodic h (2 * π))
    (n : ℤ) :
    ENNReal.ofReal (‖cf h n‖ ^ 2) ≤
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioo (-π) π, ‖h θ‖ₑ ^ 2 := by sorry
