-- Prove2me | Theorems.hex_d8.hex_a8.Thm_HumanVerification_CauchyCrofton_lt_inner_radPt_of_blocking
-- name    : HumanVerification.CauchyCrofton.lt_inner_radPt_of_blocking
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:01:45.293751+00:00
-- url     : https://prove2.me/theorems/d8a88b51-5ea8-42df-88cc-045a5ca5bd21
-- title:
--   Cauchy Crofton: lt inner rad Pt of blocking
-- statement:
--   Convenient corollary of `blocking`: the radial point in an intermediate direction strictly
--   exceeds the smaller of two positive values, when the larger one is strict.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L386-L395
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L386-L395

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.lt_inner_radPt_of_blocking {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hlt : γ - α ≤ Real.pi) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : a • circleVec α ∈ (K : Set Point2)) (hy : c • circleVec γ ∈ (K : Set Point2))
    {n : Point2} {d : ℝ} (hd : 0 < d)
    (hxn : d ≤ (inner ℝ (a • circleVec α) n : ℝ))
    (hyn : d < (inner ℝ (c • circleVec γ) n : ℝ)) :
    d < (inner ℝ (radPt K β) n : ℝ) := by sorry
