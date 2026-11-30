-- Prove2me | Theorems.hex_75.hex_60.Thm_FullHolant_Supplement_lemma_F_6_21_odd_closure_and_cycles
-- name    : FullHolant.Supplement.lemma_F_6_21_odd_closure_and_cycles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:18:20.038965+00:00
-- url     : https://prove2.me/theorems/7560bc51-f5e7-537b-9b07-636f02bc38b0
-- title:
--   Lemmas F.6.20–F.6.21 (steps) — closing a common pair gives $1-r\neq0$ for $r\in-\mu_N$, $N$ odd; $k-1$ alternating cycles force exactly one four-cycle
-- statement:
--   1. **Closing scalar.** Let $N$ be odd and let $r \in \mathbb C$ satisfy $(-r)^N = 1$, i.e. $r \in -\mu_N$. Then
--   $$1 - r \neq 0 .$$
--   2. **Cycle count.** Let the union of two perfect matchings, each with $k$ edges, split into $b$ alternating cycles, where cycle $c$ contains $\ell_c \ge 1$ edges of each matching (a common edge is a cycle with $\ell_c = 1$). Then $\sum_c \ell_c = k$. If $b = k-1$, i.e.
--   $$\sum_{c=1}^{b} \ell_c = b + 1, \qquad \ell_c \ge 1,$$
--   then exactly one cycle has $\ell_c = 2$, a four-cycle, and every other cycle has $\ell_c = 1$, a common edge.
--
--   In Proposition F.6.21, item 1 shows that closing a common binary factor with its supported-xor kernel at phase $1$ multiplies the three contractions by the same nonzero scalar. In Lemma F.6.20, item 2 shows that two matchings whose cosets meet in a hyperplane differ only on four variables.
--
--   **Formalization Note.** Item 2 is stated for cycle sizes $\ell : \{1,\dots,b\} \to \mathbb N$ with $\sum_c \ell_c = b+1$, which is the condition $b = k-1$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081: proof of Proposition F.6.21 ('For a binary ratio r ∈ −µ_N, this gives a nonzero multiple of 1 − r, nonzero because N is odd'), p.F-44 (PDF p.62); proof of Lemma F.6.20 ('The union of two perfect matchings is a disjoint union of alternating even cycles, counting a common edge as a two-cycle. If there are k = m/2 edges and b components ... Here b = k − 1, so exactly one component is a four-cycle and all other edges coincide'), p.F-44 (PDF p.62).

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

namespace FullHolant.Supplement

theorem lemma_F_6_21_odd_closure_and_cycles (N : ℕ) (hN : Odd N) (r : ℂ) (hr : (-r) ^ N = 1)
    (b : ℕ) (ℓ : Fin b → ℕ) (hpos : ∀ i, 1 ≤ ℓ i) (hsum : ∑ i, ℓ i = b + 1) :
    1 - r ≠ 0 ∧ ∃ i, ℓ i = 2 ∧ ∀ j, j ≠ i → ℓ j = 1 := by sorry

end FullHolant.Supplement
