-- Prove2me | Theorems.hex_88.hex_f5.Thm_P10ZeroGreedyExtractionTheorem
-- name    : P10ZeroGreedyExtractionTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T22:54:20.79748+00:00
-- url     : https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6
-- title:
--   Extracting an exact-size support term with one query per variable
-- statement:
--   Let $A$ be a finite family of subsets of an $n$-element set. Suppose $A$ contains at least one set of size $\delta$. Starting with all variables available, process each variable once: remove it whenever a set in $A$ of size $\delta$ remains among the available variables. Then the final available set $U$ satisfies
--
--   $$
--   U\in A,\qquad |U|=\delta,\qquad \text{number of candidate-existence queries}=n.
--   $$
--
--   This is a zero-restriction self-reduction for extracting one exact-size support term. The query count treats candidate existence as an oracle; it does not claim that each query, or the entire procedure, runs in polynomial bit time. The returned set is a minimum-size member only when $\delta$ is already known to be the minimum size.
-- source:
--   P10 low-degree sparse-FBDD research, zero-only support self-reduction. Related bounded-residue existence criterion: https://prove2.me/theorems/e0362792-b548-594a-83de-25b1bd863b07 .

import Definitions.hex_63.hex_85.Def_P10ZeroGreedy

theorem P10ZeroGreedyExtractionTheorem {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ) (h : (P10ZeroGreedy.degreeCandidates A δ Finset.univ).Nonempty) : let q := P10ZeroGreedy.zeroRunCount A δ (List.finRange n) (Finset.univ, ∅); q.1.1 ∈ A ∧ q.1.1.card = δ ∧ q.2 = n := by sorry
