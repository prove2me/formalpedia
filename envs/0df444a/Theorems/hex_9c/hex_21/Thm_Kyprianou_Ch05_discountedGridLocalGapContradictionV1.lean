-- Prove2me | Theorems.hex_9c.hex_21.Thm_Kyprianou_Ch05_discountedGridLocalGapContradictionV1
-- name    : Kyprianou.Ch05.discountedGridLocalGapContradictionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:33:13.816261+00:00
-- url     : https://prove2.me/theorems/9c216654-3f0b-45af-8374-bed23356a3e7
-- title:
--   Discounted hitting grid contradiction under a local intermediate-value exclusion
-- statement:
--   Choose a hole in the closed null set of absolute high-level points inside (0,δ). The least grid threshold crossing lies at distance at least δ by the local exclusion of intermediate h values. A sufficiently fine intermediate grid point then falls in the hole, contradicting the high-level condition.
-- source:
--   Bretagnolle (1971), Theorems 2–3; hitting probability grid argument

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedGridLocalGapContradictionV1
    (h : ℝ → ℝ) (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (C : Set ℝ) (hc : IsClosed C) (hn : volume C = 0)
    (hC : ∀ x, a ≤ h x → |x| ∈ C)
    (hmul : ∀ x y, h x * h y ≤ h (x + y))
    (hdecay : ∀ r : ℝ, r ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ h ((k : ℝ) * r) < a)
    (hgap : ∀ x : ℝ, x ≠ 0 → |x| < δ → a^2 ≤ h x → h x < a → False)
    (hnear : ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, r ≠ 0 ∧ |r| < ε ∧ a ≤ h r) : False := by sorry
