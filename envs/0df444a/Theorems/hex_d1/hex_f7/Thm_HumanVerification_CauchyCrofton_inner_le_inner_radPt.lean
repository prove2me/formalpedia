-- Prove2me | Theorems.hex_d1.hex_f7.Thm_HumanVerification_CauchyCrofton_inner_le_inner_radPt
-- name    : HumanVerification.CauchyCrofton.inner_le_inner_radPt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:19.478038+00:00
-- url     : https://prove2.me/theorems/d1f7793a-7891-5186-9caf-f02e46d38060
-- title:
--   Cauchy Crofton: inner le inner rad Pt
-- statement:
--   **Blocking lemma, basic form.** If a point `x` of `K` lies on the ray with direction
--   `circleVec β` at positive distance and has nonnegative inner product with `n`, then the radial
--   boundary point in direction `β` has at least as large an inner product with `n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L305-L313
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L305-L313

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.inner_le_inner_radPt {β μ : ℝ} (hμ : 0 < μ)
    (hx : μ • circleVec β ∈ (K : Set Point2)) {n : Point2}
    (hn : 0 ≤ (inner ℝ (μ • circleVec β) n : ℝ)) :
    (inner ℝ (μ • circleVec β) n : ℝ) ≤ (inner ℝ (radPt K β) n : ℝ) := by sorry
