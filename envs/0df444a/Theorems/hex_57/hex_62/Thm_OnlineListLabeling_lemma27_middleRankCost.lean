-- Prove2me | Theorems.hex_57.hex_62.Thm_OnlineListLabeling_lemma27_middleRankCost
-- name    : OnlineListLabeling.lemma27_middleRankCost
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:39:51.127722+00:00
-- url     : https://prove2.me/theorems/57620424-7519-570f-8ecb-b5898952aa1c
-- title:
--   Lemma 27 — edit cost for middle-range insertion ranks
-- statement:
--   Under the §6 density assumptions, insert uniformly at one of the integer ranks in $[n/4,n/2]$ and then delete the largest element. The expected total cost is at least a positive constant times $\sum_{j\in J}(\Delta_j+1/j)^{-1}$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 21, Lemma 27. https://arxiv.org/pdf/2203.02763v3#page=22

import Definitions.hex_92.hex_e8.Def_OnlineListLabeling_BlockImbalance

namespace OnlineListLabeling

theorem lemma27_middleRankCost :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, 8 ≤ m₀ ∧
      ∀ (m n ceiling : ℕ) (ε : ℝ), m₀ ≤ m → lowerDensity m n ε →
        reciprocalCubeRoot m ≤ ε → ε ≤ 1 / c → ∀ h : n + 1 ≤ ceiling,
          ∀ A : HistoryIndependent m ceiling,
            C * reciprocalImbalanceSum A h c ε ≤ middlePairCost A h := by sorry

end OnlineListLabeling
