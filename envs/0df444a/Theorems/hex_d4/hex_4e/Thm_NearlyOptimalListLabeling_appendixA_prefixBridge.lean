-- Prove2me | Theorems.hex_d4.hex_4e.Thm_NearlyOptimalListLabeling_appendixA_prefixBridge
-- name    : NearlyOptimalListLabeling.appendixA_prefixBridge
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:02:09.162405+00:00
-- url     : https://prove2.me/theorems/d44edee7-1b5c-5445-b211-2defdfe27196
-- title:
--   Appendix A — whole phases give a mixed-update prefix bound
-- statement:
--   Let $b\ge1$, $2b\le m$, and $n+b\le m$. Suppose an empty $2b$-slot array supports up to $b$ insertions at expected cost at most $U$ times the length of any prefix, with $U\ge1$. Suppose also that from any supplied $n$-item layout in $m$ slots, a full phase of exactly $b$ insertions has expected cost at most $B\ge0$, including setup. Then an online policy for $m$ slots and live limit $n$ handles arbitrary legal insertions and deletions from empty, with expected charge on each fixed prefix of length $i$ at most
--
--   $$
--   i\left(U+\frac{B+m+b}{b}\right).
--   $$
--
--   **Formalization note.** This is a supplementary reduction for Appendix A. The two size inequalities fit the initial half-array block and a padded dense block respectively. The budget allows at most $m$ repacking charge and $b$ deletion charges per dense block. For Lemma 26 use $\eta=(m-n)/m$, $b=\lceil(m-n)/3\rceil$, $U=t(b)$, and $B=C b(t(m)+1)/\eta$. Then $m/b\le3/\eta$ and $t(b)\le t(m)$, yielding a uniform $O((t(m)+1)/\eta)$ mixed-update prefix bound. In Theorem 1, $m<2n$ and $\eta=\delta/(1+\delta)$. Combining with the half-array See-Saw rate yields $O(\delta^{-1}(\log n)(\log\log n)^3)$.
-- source:
--   Supplement to Appendix A, Bender et al., Nearly Optimal List Labeling, pp. 33–35. https://arxiv.org/pdf/2405.00807v1#page=34

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem
open OnlineListLabeling

namespace NearlyOptimalListLabeling

theorem appendixA_prefixBridge (m n b : ℕ) (hb : 0 < b)
    (hWarmSize : 2 * b ≤ m) (hDenseSize : n + b ≤ m)
    (warmCost denseBudget : ℝ) (hWarmCost : 1 ≤ warmCost) (hBudget : 0 ≤ denseBudget)
    (hWarm : BatchBound (2 * b) 0 b warmCost)
    (hDense : CompletionBound m n b denseBudget) :
    ∃ A : Policy (Layout m) n,
      A.amortized relabelCharge (warmCost + (denseBudget + m + b) / b) := by sorry

end NearlyOptimalListLabeling
