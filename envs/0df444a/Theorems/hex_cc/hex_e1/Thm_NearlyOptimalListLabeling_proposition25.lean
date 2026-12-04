-- Prove2me | Theorems.hex_cc.hex_e1.Thm_NearlyOptimalListLabeling_proposition25
-- name    : NearlyOptimalListLabeling.proposition25
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:01:47.197555+00:00
-- url     : https://prove2.me/theorems/cce18fea-a52a-597c-8156-1db4c160dad4
-- title:
--   Proposition 25 — reducing mixed updates to insertions
-- statement:
--   For $n<m$, let $\eta=(m-n)/m$. Suppose a batch can start with any number of items up to $n$ and accept $\max(1,\lfloor(m-n)/3\rfloor)$ insertions at amortized expected cost $t\ge1$. An online policy can then support mixed inserts and deletes under live limit $n$ at cost
--   $$
--   O(t+1/\eta)
--   $$
--   per operation.
--
--   Here $\eta$ is the free fraction of the physical array. The live limit is $n=(1-\eta)m$, consistent with the proof of Proposition 25.
--
--   **Formalization note.** Appendix A measures vacancy as $\eta=(m-n)/m$. The draft uses $n=(1-\eta)m$ and batch size based on $\eta m/3$, correcting the two occurrences of $n$ in place of $m$. A minimum batch length of one handles small integral slack. The premise is a prefix bound for every allowed starting count, with setup free. The whole-phase bridge provides an alternative route from Lemma 26 to the mixed-update conclusion.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, Appendix A, p. 33. https://arxiv.org/pdf/2405.00807v1#page=34

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem
open OnlineListLabeling

namespace NearlyOptimalListLabeling

theorem proposition25 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), n < m → ∀ t : ℝ, 1 ≤ t →
      (∀ s ≤ n, BatchBound m s (max 1 ((m - n) / 3)) t) →
      ∃ A : Policy (Layout m) n,
        A.amortized relabelCharge (C * (t + 1 / vacancy n m)) := by sorry

end NearlyOptimalListLabeling
