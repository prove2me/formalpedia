-- Prove2me | Theorems.hex_93.hex_97.Thm_P06MomentThresholdNesting
-- name    : P06MomentThresholdNesting
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:24:52.464821+00:00
-- url     : https://prove2.me/theorems/93978af9-d65d-5f31-bb33-2c02ae66eefb
-- title:
--   Chebyshev threshold supports strictly expand with budget in every positive order
-- statement:
--   For every integer order and 0 ≤ k₂ ≤ k₁ ≤ 1, the strict threshold set at k₁ is contained in the set at k₂. For every positive integer order, the inclusion is proper whenever k₂ < k₁. The complementary parameter k decreases as budget increases. This theorem establishes properties of threshold sets only; it does not assert optimality or feasibility for every moment order.
-- source:
--   P06-11 continuous moment model, 2026-12-12 21:08 UTC, GitLab event P06-11:20261212T210818Z:01.

import Definitions.hex_8c.hex_45.Def_P06MomentThresholdResult

theorem P06MomentThresholdNesting : (∀ (m : ℤ) (k₁ k₂ : ℝ),
    0 ≤ k₂ → k₂ ≤ k₁ → k₁ ≤ 1 →
    MomentThreshold.active m k₁ ⊆ MomentThreshold.active m k₂) ∧
  (∀ (m : ℕ) (k₁ k₂ : ℝ), 1 ≤ m →
    0 ≤ k₂ → k₂ < k₁ → k₁ ≤ 1 →
    MomentThreshold.active (m : ℤ) k₁ ⊂ MomentThreshold.active (m : ℤ) k₂) := by sorry
