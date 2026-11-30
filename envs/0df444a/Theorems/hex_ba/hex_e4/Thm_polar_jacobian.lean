-- Prove2me | Theorems.hex_ba.hex_e4.Thm_polar_jacobian
-- name    : polar_jacobian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:46.655131+00:00
-- url     : https://prove2.me/theorems/bae40595-f16c-522c-bbcf-149e7c21bb2a
-- title:
--   polar jacobian: polar jacobian
-- statement:
--   The oriented real Jacobian of `(r, θ) ↦ F(r e^{iθ})` equals `r |F'(r e^{iθ})|²`:
--   with `∂_r γ = e^{iθ} F'` and `∂_θ γ = i r e^{iθ} F'`,
--   `Re(∂_r γ) Im(∂_θ γ) - Re(∂_θ γ) Im(∂_r γ) = r ‖F'‖²`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L308-L317
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L308-L317

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex

theorem polar_jacobian (r θ : ℝ) (d : ℂ) :
    (exp (θ * I) * d).re * (I * r * exp (θ * I) * d).im
      - (I * r * exp (θ * I) * d).re * (exp (θ * I) * d).im = r * ‖d‖ ^ 2 := by sorry
