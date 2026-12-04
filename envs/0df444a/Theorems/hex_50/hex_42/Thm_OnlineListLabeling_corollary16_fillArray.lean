-- Prove2me | Theorems.hex_50.hex_42.Thm_OnlineListLabeling_corollary16_fillArray
-- name    : OnlineListLabeling.corollary16_fillArray
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:38:11.70587+00:00
-- url     : https://prove2.me/theorems/50424f65-1bbb-5049-b44a-b58b718a08eb
-- title:
--   Corollary 16 — insertion-only filling cost
-- statement:
--   For each sufficiently large $m$, there is one online scheme that fills an initially empty array of $m$ slots for every legal insertion-only sequence of length $m$. Its total expected relabeling cost is $O(m\log^{5/2}m)$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 14, Corollary 16. https://arxiv.org/pdf/2203.02763v3#page=15

import Definitions.hex_46.hex_bf.Def_OnlineListLabeling_OnlineCost

namespace OnlineListLabeling

theorem corollary16_fillArray :
    ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, 2 ≤ m₀ ∧
      ∀ m ≥ m₀, ∃ A : Policy (Layout m) m,
        ∀ trace : Trace m 0 m, trace.insertOnly →
          A.expectedTotal relabelCharge trace ≤ ENNReal.ofReal (C * m * logCost m * logThreeHalves m) := by sorry

end OnlineListLabeling
