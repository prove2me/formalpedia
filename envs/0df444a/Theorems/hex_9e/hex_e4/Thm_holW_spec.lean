-- Prove2me | Theorems.hex_9e.hex_e4.Thm_holW_spec
-- name    : holW_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:59:37.044518+00:00
-- url     : https://prove2.me/theorems/9ee44e1a-f3d0-57a0-a02c-23ffc703db82
-- title:
--   hol W spec: hol W spec
-- statement:
--   The angular transport `W_r` solves its equation on `[0, 2π]`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L801-L807
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L801-L807

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}

theorem holW_spec {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {r : ℝ}
    (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) :
    holW F k r 0 = 1 ∧ ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt (holW F k r) (coefAng F k r θ * holW F k r θ) (Icc 0 (2 * π)) θ := by sorry
