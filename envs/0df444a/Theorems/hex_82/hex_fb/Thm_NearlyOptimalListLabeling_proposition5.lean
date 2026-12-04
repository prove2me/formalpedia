-- Prove2me | Theorems.hex_82.hex_fb.Thm_NearlyOptimalListLabeling_proposition5
-- name    : NearlyOptimalListLabeling.proposition5
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T21:58:35.067337+00:00
-- url     : https://prove2.me/theorems/82fbeab6-4e6d-5d79-91a6-49baa39a82fe
-- title:
--   Proposition 5 — sizes and capacity of subproblems
-- statement:
--   Every realized See-Saw subproblem $p$ stores at most $0.8m_p$ items over its lifetime. If its parent is $q$, its capacity satisfies
--   $$
--   0.49m_q\le m_p\le0.51m_q.
--   $$
--
--   Here $m_p$ denotes the integer size of the assigned subarray. The root lifetimes have no physical parent.
--
--   **Formalization note.** The bounds apply to every episode of a positive-probability run, with fixed distinct keys, rounded initial counts and a sufficiently large array for each $b>0$ and $a\ge100b$. The parent clause supplies a matching episode for the stored parent identifier. The original numerical bounds remain exact obligations after rounding.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.1, pp. 8–9. https://arxiv.org/pdf/2405.00807v1#page=9

import Definitions.hex_c2.hex_01.Def_NearlyOptimalListLabeling_Execution

namespace NearlyOptimalListLabeling

theorem proposition5 (a b : ℝ) (hb : 0 < b) (hab : 100 * b ≤ a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (leaf : LeafRule) (initial inserts : List ℕ),
      Execution.AdmissibleInput m initial inserts →
      ∀ run ∈ (Execution.law ⟨m / 2, a, b⟩ leaf m initial inserts).support,
      ∀ e ∈ run.episodes,
        5 * (e.segment.initial.length + e.segment.arrivals.length) ≤ 4 * e.segment.capacity ∧
        ∀ id, e.segment.parent = some id →
          ∃ parent ∈ run.episodes, parent.segment.id = id ∧
            49 * parent.segment.capacity ≤ 100 * e.segment.capacity ∧
            100 * e.segment.capacity ≤ 51 * parent.segment.capacity := by sorry

end NearlyOptimalListLabeling
