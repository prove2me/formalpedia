-- Prove2me | Theorems.hex_d9.hex_87.Thm_ChoresWMMS_slot_count_bound
-- name    : ChoresWMMS.slot_count_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:01:09.415943+00:00
-- url     : https://prove2.me/theorems/d987a9bf-d7c4-54b8-aeee-22b6abaaadf6
-- title:
--   Slot count $m\le\sum_i\lceil\sum_h x_{ih}\rceil<m+n$ (Lemma 4.9)
-- statement:
--   The slot graph of the assignment rounding has fewer than $m+n$ slots (Lemma 4.9 / Algorithm 1, Phase IV).
--
--   Let $N$ be a nonempty finite set of $n$ agents and $M$ a finite set of $m$ chores, and let $x=(x_{ih})$ be a nonnegative fractional assignment covering every chore exactly once: $\sum_i x_{ih}=1$ for every $h\in M$. Agent $i$ receives $q_i=\big\lceil\sum_h x_{ih}\big\rceil$ unit slots (line 15 of Algorithm 1). Then
--   $$
--   m\ \le\ \sum_{i\in N} q_i\ <\ m+n .
--   $$
--
--   The proof of Lemma 4.9 concludes that "the slot graph has polynomial size, and bipartite matching is polynomial time". This lemma makes the size bound explicit: the bipartite graph $H$ between chores and slots has $m$ left vertices and at least $m$ but fewer than $m+n$ right vertices.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Algorithm 1 line 15 (q_i ← ⌈∑_h x_ih⌉), p. 6, and proof of Lemma 4.9, p. 10: 'Finally, the slot graph has polynomial size, and bipartite matching is polynomial time.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem slot_count_bound {N M : Type} [Fintype N] [Fintype M] [Nonempty N] (x : N → M → ℝ)
    (hx : ∀ i h, 0 ≤ x i h) (hcov : ∀ h, ∑ i, x i h = 1) :
    (Fintype.card M : ℝ) ≤ ∑ i, (⌈∑ h, x i h⌉₊ : ℝ) ∧
      ∑ i, (⌈∑ h, x i h⌉₊ : ℝ) < Fintype.card M + Fintype.card N := by sorry

end ChoresWMMS
