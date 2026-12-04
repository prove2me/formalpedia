-- Prove2me | Theorems.hex_9c.hex_16.Thm_OnlineListLabeling_theorem29_sparseBound
-- name    : OnlineListLabeling.theorem29_sparseBound
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:41:34.858702+00:00
-- url     : https://prove2.me/theorems/9c16b179-742b-5437-b8a3-bdd1fa581161
-- title:
--   Theorem 29 — sparse expected amortized upper bound
-- statement:
--   Let $\tau=\tau(N)$ satisfy $16\le\tau\le N^{o(1)}$. For fixed capacity $m$ and occupancy ceiling $N$ with $m\ge\tau(N)N$, there exists an online policy whose expected amortized cost over every finite legal edit sequence from empty is $O(\log^{3/2}N/\sqrt{\log\tau(N)})$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 21, Theorem 29. https://arxiv.org/pdf/2203.02763v3#page=22

import Definitions.hex_46.hex_bf.Def_OnlineListLabeling_OnlineCost

namespace OnlineListLabeling

theorem theorem29_sparseBound :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℕ → ℝ, SparseRatio τ →
      SparseBound τ (fun N => C * logThreeHalves N / Real.sqrt (Real.logb 2 (τ N))) := by sorry

end OnlineListLabeling
