-- Prove2me | Theorems.hex_d9.hex_80.Thm_OnlineListLabeling_lemma12_randomInsert
-- name    : OnlineListLabeling.lemma12_randomInsert
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:37:01.871163+00:00
-- url     : https://prove2.me/theorems/d980d9d9-caae-585f-befb-7683ffa43c31
-- title:
--   Lemma 12 — corrected canonical-endpoint insertion target
-- statement:
--   **False as stated in the paper.** For the stored-pivot recursive updater in §5.2, a uniform-rank insertion after a legal oblivious history can exceed the asserted expected per-edit bound.
--
--   **Corrected Lean target.** The declaration concerns the expected relabeling distance between two canonical endpoint layouts with shared priorities and a uniform insertion rank. The canonical-endpoint upper bound is an open proof target.
--
--   ### Recursive updater
--
--   The fixed append prefix and stale-pivot lower bound in the Lemma 11 review note apply directly to insertion. In the final step choose the insertion rank uniformly from $1,\ldots,N+1$. Conditional on inserting in the first $N/8$ ranks, the old left child receives the edit and the root pivot is retained. The increase in the left child’s candidate radius is $\Omega(N/\log N)$, and the extra rank changes the candidate endpoints by $O(1)$. The new pivot lies far beyond the stored candidate window with probability $\Omega(1/\sqrt{\log N})$. At least $\Omega(N/\log N)$ surviving items then cross the midpoint of the left subarray. The expected relabeling cost is $\Omega(N/(\log N)^{3/2})$ against the stored-pivot updater.
--
--   This construction uses a uniform next rank after an oblivious prefix. The paper’s step from deletion to insertion uses symmetry, which the literal updater also fails as described in the Observation 8 review note. The stated insertion counterexample uses its own final insertion experiment. A theorem about one edit from a fresh canonical pre-state, or a theorem for a repaired updater, must state that model explicitly. [Paper, §§5.1–5.2](https://arxiv.org/pdf/2203.02763v3#page=9)
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 12, Lemma 12. https://arxiv.org/pdf/2203.02763v3#page=13

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem lemma12_randomInsert :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ), n₀ ≤ n →
        0 < ε → ε < 1 → (1 + ε) * ((n + 1 : ℕ) : ℝ) ≤ m →
          mean (zenoEditCost m n ε) ≤ C / ε * logThreeHalves n := by sorry

end OnlineListLabeling
