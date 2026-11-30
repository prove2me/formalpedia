-- Prove2me | Theorems.hex_b2.hex_b3.Thm_Kyprianou_Ch05_discountedHitClusterLocalGapV1
-- name    : Kyprianou.Ch05.discountedHitClusterLocalGapV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:33:55.278713+00:00
-- url     : https://prove2.me/theorems/b2b395d1-fa40-46f3-951d-b8024f2fe50d
-- title:
--   Cluster trichotomy excludes intermediate hitting values near zero
-- statement:
--   If no punctured neighbourhood excludes the intermediate value interval, choose points tending to zero with h-values in [a²,a]. Compactness yields a convergent subsequence whose positive limit is less than h(0) and one, contrary to the cluster classification.
-- source:
--   Bretagnolle (1971), Theorems 2–3; hitting probability cluster argument

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitClusterLocalGapV1
    (h : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (ha0 : a < h 0) (ha1 : a < 1)
    (hcluster : ∀ (y : ℕ → ℝ) (c : ℝ),
      (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      Tendsto (h ∘ y) atTop (nhds c) → c = 0 ∨ c = h 0 ∨ c = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≠ 0 → |x| < δ →
      a^2 ≤ h x → h x < a → False := by sorry
