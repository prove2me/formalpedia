-- Prove2me | Theorems.hex_85.hex_ba.Thm_hasDerivAt_circleCurve
-- name    : hasDerivAt_circleCurve
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:38.988207+00:00
-- url     : https://prove2.me/theorems/85ba31c2-91e4-4afc-a771-12680cde065f
-- title:
--   has Deriv At circle Curve: has Deriv At circle Curve
-- statement:
--   The derivative of the boundary curve `γ_r(θ) = F(r e^{iθ})`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9101-L9113
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9101-L9113

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)

theorem hasDerivAt_circleCurve {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {r θ : ℝ}
    (hr : (r : ℂ) * exp (θ * I) ∈ U) :
    HasDerivAt (fun t : ℝ => F (r * exp (t * I))) (dAng F r θ) θ := by sorry
