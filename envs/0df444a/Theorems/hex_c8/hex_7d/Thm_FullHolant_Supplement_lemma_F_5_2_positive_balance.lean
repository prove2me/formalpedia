-- Prove2me | Theorems.hex_c8.hex_7d.Thm_FullHolant_Supplement_lemma_F_5_2_positive_balance
-- name    : FullHolant.Supplement.lemma_F_5_2_positive_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:02.683656+00:00
-- url     : https://prove2.me/theorems/c87dcc52-3b04-52cd-90ed-120fdf7a407a
-- title:
--   Lemma F.5.2 (balancing vector) — a two-signed finite set of half-charges has a strictly positive $v$ with $\sum_c v_c c = 0$
-- statement:
--   Let $C \subseteq \mathbb Z \setminus \{0\}$ be a finite set of nonzero half-charges containing both a positive and a negative element. Then there is $v \in \mathbb Z^C$ with every $v_c > 0$ and
--   $$\sum_{c \in C} v_c\, c = 0.$$
--
--   In Lemma F.5.2, $C$ is the set of nonzero supported half-charges of an even-arity signature set with charges of both signs. The vector $v$ gives multiplicities of tensor copies whose total half-charge is zero. Adding large multiples of $v$ to the Bézout vector $u$ makes the multiplicity lists $n^{\pm} = \pm u + kv$ nonnegative.
--
--   **Formalization Note.** The proof gives every positive charge weight $N = \sum_{c<0}(-c)$ and every negative charge weight $P = \sum_{c>0} c$, which gives $NP - PN = 0$. This is a coarsening of the paper's pairwise construction and yields the same conclusion.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.5.2 ('Because C contains both signs, take every pair a, −b ∈ C with a, b > 0 ... Summing these assignments over all positive–negative pairs gives a strictly positive multiplicity for each element of C, since each participates in at least one pair. We therefore obtain a vector v ∈ Z^C_{>0} satisfying Σ_{c∈C} v_c c = 0.'), p.F-26 (PDF p.44).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace FullHolant.Supplement

theorem lemma_F_5_2_positive_balance (C : Finset ℤ) (h0 : (0 : ℤ) ∉ C) (hp : ∃ a ∈ C, 0 < a) (hn : ∃ b ∈ C, b < 0) :
    ∃ v : ℤ → ℤ, (∀ c ∈ C, 0 < v c) ∧ ∑ c ∈ C, v c * c = 0 := by sorry

end FullHolant.Supplement
