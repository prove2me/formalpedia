-- Prove2me | Theorems.hex_5f.hex_02.Thm_HumanVerification_CauchyCrofton_le_inner_radPt_of_blocking
-- name    : HumanVerification.CauchyCrofton.le_inner_radPt_of_blocking
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:03:25.899877+00:00
-- url     : https://prove2.me/theorems/5f020819-fc51-51c8-9020-ca6d9753e2ef
-- title:
--   Cauchy Crofton: le inner rad Pt of blocking
-- statement:
--   Weak version of `lt_inner_radPt_of_blocking`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L410-L419
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L410-L419

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.le_inner_radPt_of_blocking {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hlt : γ - α ≤ Real.pi) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : a • circleVec α ∈ (K : Set Point2)) (hy : c • circleVec γ ∈ (K : Set Point2))
    {n : Point2} {d : ℝ} (hd : 0 < d)
    (hxn : d ≤ (inner ℝ (a • circleVec α) n : ℝ))
    (hyn : d ≤ (inner ℝ (c • circleVec γ) n : ℝ)) :
    d ≤ (inner ℝ (radPt K β) n : ℝ) := by sorry
