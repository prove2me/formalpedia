-- Prove2me | Theorems.hex_ce.hex_1b.Thm_P2M_HumanVerification_CauchyCrofton_lt_inner_radPt_of_blocking__7ebdec286637
-- name    : P2M_HumanVerification_CauchyCrofton_lt_inner_radPt_of_blocking__7ebdec286637
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:03:07.117279+00:00
-- url     : https://prove2.me/theorems/ce1bf437-46de-50c5-a6f7-2d799fff0d22
-- title:
--   P2 M Human Verification Cauchy Crofton lt inner rad Pt of blocking  7ebdec286637: P2 M Human Verification Cauchy Crofton lt inner rad Pt of blocking  7ebdec286637
-- statement:
--   Variant of `lt_inner_radPt_of_blocking` with the strict bound on the left.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L398-L407
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L398-L407

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem P2M_HumanVerification_CauchyCrofton_lt_inner_radPt_of_blocking__7ebdec286637 {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hlt : γ - α ≤ Real.pi) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : a • circleVec α ∈ (K : Set Point2)) (hy : c • circleVec γ ∈ (K : Set Point2))
    {n : Point2} {d : ℝ} (hd : 0 < d)
    (hxn : d < (inner ℝ (a • circleVec α) n : ℝ))
    (hyn : d ≤ (inner ℝ (c • circleVec γ) n : ℝ)) :
    d < (inner ℝ (radPt K β) n : ℝ) := by sorry

alias «HumanVerification».«CauchyCrofton».«lt_inner_radPt_of_blocking'» := P2M_HumanVerification_CauchyCrofton_lt_inner_radPt_of_blocking__7ebdec286637
