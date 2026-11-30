-- Prove2me | Theorems.hex_6f.hex_3b.Thm_AvramDividend_Classical_avram_a07_continuous_masked_grid_clipping_error_tendsto_zero
-- name    : AvramDividend.Classical.avram_a07_continuous_masked_grid_clipping_error_tendsto_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:36:26.020132+00:00
-- url     : https://prove2.me/theorems/6f3b6530-c469-5545-aebc-3616b18c3387
-- title:
--   Vanishing final-cell clipping error for bounded masked continuous-path grid sums
-- statement:
--   For a continuous path at the stop, bounded weights masked at and after the stop, and monotone grids of vanishing maximum width, the full-grid weighted increment sum and its clipped counterpart differ by a quantity tending to zero.
-- source:
--   A07 stopped Gaussian grid consistency

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.NNReal.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Set
open scoped NNReal Topology BigOperators

theorem AvramDividend.Classical.avram_a07_continuous_masked_grid_clipping_error_tendsto_zero (R : ℝ≥0 → ℝ) (ρ : ℝ≥0)
    (hR : ContinuousAt R ρ)
    (s : ℕ → ℕ → ℝ≥0) (δ : ℕ → ℝ≥0)
    (hs : ∀ m, Monotone (s m))
    (hwidth : ∀ m i, s m (i+1) - s m i ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0))
    (G : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ m i, |G m i| ≤ B)
    (hMask : ∀ m i, ρ ≤ s m i → G m i = 0) :
    Tendsto (fun m => (∑ i ∈ Finset.range (m+1),
      G m i * (R (s m (i+1)) - R (s m i))) -
      (∑ i ∈ Finset.range (m+1),
      G m i * (R (min (s m (i+1)) ρ) - R (min (s m i) ρ))))
      atTop (𝓝 0)  := by sorry
