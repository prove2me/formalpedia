-- Prove2me | Theorems.hex_99.hex_e1.Thm_OnlineListLabeling_proposition21_costFromImbalance
-- name    : OnlineListLabeling.proposition21_costFromImbalance
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:40:13.733762+00:00
-- url     : https://prove2.me/theorems/99e19d8a-6f54-5ab1-90fa-801073480683
-- title:
--   Proposition 21 — edit cost from expected imbalances
-- statement:
--   Under the §6 density assumptions, insert at a uniformly random legal rank and delete the largest element. The expected sum of the two costs is $\Omega(\sum_{j\in J}(\Delta_j+1/j)^{-1})$, where $\Delta_j$ averages adjusted imbalance over circular start slots and the history-independent layout law at occupancy $n$.
--
--   **Formalization note.** The PDF gives two different rank ranges in the proposition and its proof. This statement uses the $n+1$ legal ranks specified in §2 and Theorem 18.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 16, Proposition 21. https://arxiv.org/pdf/2203.02763v3#page=17

import Definitions.hex_92.hex_e8.Def_OnlineListLabeling_BlockImbalance

namespace OnlineListLabeling

theorem proposition21_costFromImbalance :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, 8 ≤ m₀ ∧
      ∀ (m n ceiling : ℕ) (ε : ℝ), m₀ ≤ m → lowerDensity m n ε →
        reciprocalCubeRoot m ≤ ε → ε ≤ 1 / c → ∀ h : n + 1 ≤ ceiling,
          ∀ A : HistoryIndependent m ceiling,
            C * reciprocalImbalanceSum A h c ε ≤ randomPairCost A h := by sorry

end OnlineListLabeling
