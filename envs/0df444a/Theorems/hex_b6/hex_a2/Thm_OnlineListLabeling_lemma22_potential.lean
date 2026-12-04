-- Prove2me | Theorems.hex_b6.hex_a2.Thm_OnlineListLabeling_lemma22_potential
-- name    : OnlineListLabeling.lemma22_potential
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:38:54.528209+00:00
-- url     : https://prove2.me/theorems/b6a223ba-5906-5d35-8216-a579b0b9e81a
-- title:
--   Lemma 22 — one-slot potential controls squared imbalances
-- statement:
--   For a fixed configuration, choose a one-slot block uniformly among all starting slots. Its expected potential $\mathbb E[\phi(x)]$ is $\Omega(\sum_{j\in J}\Delta_j(A)^2)$. The potential of a block is the square of the positive part of its density minus the live-block cutoff.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 17, Lemma 22. https://arxiv.org/pdf/2203.02763v3#page=18

import Definitions.hex_92.hex_e8.Def_OnlineListLabeling_BlockImbalance

namespace OnlineListLabeling

theorem lemma22_potential :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, 8 ≤ m₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (A : Layout m n), m₀ ≤ m → lowerDensity m n ε →
        reciprocalCubeRoot m ≤ ε → ε ≤ 1 / c →
          C * (∑ j ∈ scales m, meanImbalance A c ε j ^ 2) ≤
            mean (fun start : Fin m => blockPotential A c ε 1 start.val) := by sorry

end OnlineListLabeling
