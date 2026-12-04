-- Prove2me | Theorems.hex_9f.hex_01.Thm_OnlineListLabeling_corollary20_meanImbalance
-- name    : OnlineListLabeling.corollary20_meanImbalance
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:39:40.857842+00:00
-- url     : https://prove2.me/theorems/9f01e721-d8d0-576b-ba87-b21cf1ce1d82
-- title:
--   Corollary 20 — mean adjusted imbalance
-- statement:
--   For a configuration $A$ of $n=(1-\varepsilon)m$ elements, the mean of $\Delta_j(A)$ over the dyadic scales $j\in J$ is $O(\varepsilon/\sqrt{\log n})$. Each $\Delta_j(A)$ averages over starting slots at that scale.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 16, Corollary 20. https://arxiv.org/pdf/2203.02763v3#page=17

import Definitions.hex_92.hex_e8.Def_OnlineListLabeling_BlockImbalance

namespace OnlineListLabeling

theorem corollary20_meanImbalance :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, 8 ≤ m₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (A : Layout m n), m₀ ≤ m → lowerDensity m n ε →
        reciprocalCubeRoot m ≤ ε → ε ≤ 1 / c →
          (∑ j ∈ scales m, meanImbalance A c ε j) / (scales m).card ≤
            C * ε / Real.sqrt (logCost n) := by sorry

end OnlineListLabeling
