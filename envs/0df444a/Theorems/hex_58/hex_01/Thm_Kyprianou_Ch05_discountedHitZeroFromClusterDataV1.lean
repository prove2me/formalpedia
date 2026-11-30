-- Prove2me | Theorems.hex_58.hex_01.Thm_Kyprianou_Ch05_discountedHitZeroFromClusterDataV1
-- name    : Kyprianou.Ch05.discountedHitZeroFromClusterDataV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:38:49.999655+00:00
-- url     : https://prove2.me/theorems/580123ee-5c06-4e95-a911-5b078ae0cca8
-- title:
--   Zero return payoff from cluster data and null superlevels
-- statement:
--   Combine the proved local gap and grid contradiction at half the positive return payoff to force the return payoff to vanish.
-- source:
--   Bretagnolle (1971), Theorem 3, discounted hitting argument

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitZeroFromClusterDataV1
    (h : ℝ → ℝ) (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hmul : ∀ x y, h x * h y ≤ h (x + y))
    (hdecay : ∀ a r : ℝ, 0 < a → r ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ h ((k : ℝ) * r) < a)
    (hcover : ∀ a : ℝ, 0 < a →
      ∃ C : Set ℝ, IsClosed C ∧ volume C = 0 ∧
        ∀ x, a ≤ h x → |x| ∈ C)
    (hnear : ∀ a ε : ℝ, 0 < a → a < h 0 → 0 < ε →
      ∃ r : ℝ, r ≠ 0 ∧ |r| < ε ∧ a ≤ h r)
    (hcluster : 0 < h 0 → ∀ (y : ℕ → ℝ) (c : ℝ),
      (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      Tendsto (h ∘ y) atTop (nhds c) → c = 0 ∨ c = h 0 ∨ c = 1) :
    h 0 = 0 := by sorry
