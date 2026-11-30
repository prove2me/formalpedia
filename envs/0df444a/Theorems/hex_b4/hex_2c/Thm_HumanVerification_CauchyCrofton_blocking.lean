-- Prove2me | Theorems.hex_b4.hex_2c.Thm_HumanVerification_CauchyCrofton_blocking
-- name    : HumanVerification.CauchyCrofton.blocking
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:36:58.650044+00:00
-- url     : https://prove2.me/theorems/b42cdc6f-c2aa-5aca-b97f-77a37a235d7d
-- title:
--   Cauchy Crofton: blocking
-- statement:
--   **Blocking lemma.** Let `α < β < γ` with `γ - α ≤ π`, and let `a • circleVec α` and
--   `c • circleVec γ` be points of `K` (with `a, c > 0`) whose inner products with `n` are both
--   positive.  Then the radial boundary point in the intermediate direction `β` dominates a strict
--   convex combination of the two inner products.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L319-L382
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L319-L382

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.blocking {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ) (hlt : γ - α ≤ Real.pi)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : a • circleVec α ∈ (K : Set Point2)) (hy : c • circleVec γ ∈ (K : Set Point2))
    {n : Point2}
    (hxn : 0 < (inner ℝ (a • circleVec α) n : ℝ))
    (hyn : 0 < (inner ℝ (c • circleVec γ) n : ℝ)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      (1 - lam) * (inner ℝ (a • circleVec α) n : ℝ)
          + lam * (inner ℝ (c • circleVec γ) n : ℝ)
        ≤ (inner ℝ (radPt K β) n : ℝ) := by sorry
