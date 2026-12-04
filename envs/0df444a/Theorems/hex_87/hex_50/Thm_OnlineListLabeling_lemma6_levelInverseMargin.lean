-- Prove2me | Theorems.hex_87.hex_50.Thm_OnlineListLabeling_lemma6_levelInverseMargin
-- name    : OnlineListLabeling.lemma6_levelInverseMargin
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:35:53.058308+00:00
-- url     : https://prove2.me/theorems/8750a5d6-a1bc-50c3-8eed-7d7246fb1360
-- title:
--   Lemma 6 — average inverse slack by level
-- statement:
--   For any fixed Zeno tree, let $\mathcal S_i$ be its subproblems at depth $i$ and let $\alpha_S$ be the distance of subproblem $S$ to the nearer density boundary. Then $2^{-i}\sum_{S\in\mathcal S_i}\alpha_S^{-1}=O(\varepsilon^{-1})$. Missing nodes contribute zero to the sum.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 10, Lemma 6. https://arxiv.org/pdf/2203.02763v3#page=11

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem lemma6_levelInverseMargin :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (p : Priority), n₀ ≤ n →
        0 < ε → ε < 1 → (1 + ε) * (n : ℝ) ≤ m → ∀ i : ℕ,
          (((zenoTree m n ε p).levelNodes i).map fun s => (s.slack n ε)⁻¹).sum /
            (2 : ℝ) ^ i ≤ C / ε := by sorry

end OnlineListLabeling
