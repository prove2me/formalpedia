-- Prove2me | Theorems.hex_54.hex_c9.Thm_OnlineListLabeling_lemma5_densityWalk
-- name    : OnlineListLabeling.lemma5_densityWalk
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:35:37.224012+00:00
-- url     : https://prove2.me/theorems/54c99fc9-367f-5cba-9e8a-a359b060259a
-- title:
--   Lemma 5 — the density path is a Zeno walk
-- statement:
--   Fix the priorities used to build a static Zeno embedding. Follow independent fair choices of left or right child, keeping the last density after reaching a leaf. The density path is a Zeno walk centered at $1$ with radius $\varepsilon/2$ and parameter $O(1/\sqrt{\log n})$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 9, Lemma 5. https://arxiv.org/pdf/2203.02763v3#page=10

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem lemma5_densityWalk :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (p : Priority), n₀ ≤ n →
        0 < ε → ε < 1 → (1 + ε) * (n : ℝ) ≤ m →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ C / Real.sqrt (logCost n) ∧
            ∃ choose : Choices, BoundedChoices δ choose ∧
              ∀ i (path : Fin i → Bool),
                ((zenoTree m n ε p).nodeAt i path).density n = zenoWalk 1 (ε / 2) choose i path := by sorry

end OnlineListLabeling
