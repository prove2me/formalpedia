-- Prove2me | Theorems.hex_d9.hex_b5.Thm_hasDerivAt_angular
-- name    : hasDerivAt_angular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:43.143131+00:00
-- url     : https://prove2.me/theorems/d9b545e9-9646-5409-867c-07520ea960b4
-- title:
--   has Deriv At angular: has Deriv At angular
-- statement:
--   Angular derivative: `∂_θ F(r e^{iθ}) = i r e^{iθ} F'(r e^{iθ})`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L290-L303
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L290-L303

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex

theorem hasDerivAt_angular {F : ℂ → ℂ} {r θ : ℝ}
    (hF : DifferentiableAt ℂ F (r * exp (θ * I))) :
    HasDerivAt (fun t : ℝ => F (r * exp (t * I)))
      (I * r * exp (θ * I) * deriv F (r * exp (θ * I))) θ := by sorry
