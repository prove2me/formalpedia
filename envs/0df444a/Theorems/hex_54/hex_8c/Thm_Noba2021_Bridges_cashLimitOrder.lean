-- Prove2me | Theorems.hex_54.hex_8c.Thm_Noba2021_Bridges_cashLimitOrder
-- name    : Noba2021.Bridges.cashLimitOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:02:28.927737+00:00
-- url     : https://prove2.me/theorems/548ccee1-eaff-55f8-8cb0-7693084270fa
-- title:
--   Passing a finite verification inequality to infinite horizons
-- statement:
--   Finite injection cost permits passage of the dividend bound to the limit even when dividends might initially be infinite.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashLimitOrder (l r : ℕ → ℝ≥0∞) (L R : ℝ≥0∞)
    (hl : Tendsto l atTop (𝓝 L)) (hr : ∀ n, r n ≤ R) (hR : R < ⊤)
    (β B : ℝ) (hβ : 0 ≤ β) (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hf : ∀ n, (l n : EReal) - (β : EReal)*(r n : EReal) + (z n : EReal) ≤ (B : EReal)) :
    (L : EReal) - (β : EReal)*(R : EReal) ≤ (B : EReal) := by sorry
