-- Prove2me | Theorems.hex_b7.hex_8d.Thm_fderiv_dAng_eq_zero
-- name    : fderiv_dAng_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:34:48.481843+00:00
-- url     : https://prove2.me/theorems/b78da315-f300-4681-aa15-3a293ef89358
-- title:
--   fderiv d Ang eq zero: fderiv d Ang eq zero
-- statement:
--   The tangential derivative of a function vanishing on `F(r𝕋)` vanishes.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1783-L1794
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1783-L1794

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fderiv_dAng_eq_zero (F : ℂ → ℂ) {r θ : ℝ} {ψ : ℂ → ℝ}
    (hF : DifferentiableAt ℂ F (r * exp (θ * I)))
    (hψ : DifferentiableAt ℝ ψ (F (r * exp (θ * I))))
    (hzero : ∀ t : ℝ, ψ (F (r * exp (t * I))) = 0) :
    fderiv ℝ ψ (F (r * exp (θ * I))) (dAng F r θ) = 0 := by sorry
