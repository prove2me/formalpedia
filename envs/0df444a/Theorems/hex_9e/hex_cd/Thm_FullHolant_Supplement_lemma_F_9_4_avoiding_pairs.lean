-- Prove2me | Theorems.hex_9e.hex_cd.Thm_FullHolant_Supplement_lemma_F_9_4_avoiding_pairs
-- name    : FullHolant.Supplement.lemma_F_9_4_avoiding_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:13:11.833566+00:00
-- url     : https://prove2.me/theorems/9ecd0a6b-cd53-59b6-9ceb-6ec4f007cc4d
-- title:
--   Lemma F.9.4 (pair choices) — avoiding pairs exist when few variables are excluded
-- statement:
--   Let $V$ be a finite variable set with two distinguished variables $1, 2$.
--
--   1. **Condition 1.** Suppose $|V| \ge 8$. Let $e$ be a deleted pair meeting $\{1, 2\}$, and let $\{a, b\}$ be any pair (the variables of a binary factor). Then there is a pair $r \subseteq V$ disjoint from $\{1, 2\} \cup e \cup \{a, b\}$. This set has at most $3 + 2 = 5$ elements.
--   2. **Condition 2.** Let $W \subseteq V$ avoid $1, 2$ with $|W| \ge 4$, let $k$ be a variable, and let $\{a, b\}$ be a pair meeting $\{1, 2\}$. Then there is a pair $r \subseteq W$ disjoint from $\{k\} \cup \{a, b\}$. At most two variables of $W$ are excluded, because one of $a, b$ lies outside $W$.
--
--   In the propagation argument of Lemma F.9.4, $r$ is a pair whose contraction $\partial_r F$ is already known to be an $X$-matching product. Disjointness lets the binary factor on $\{a, b\}$ survive the double contraction $\partial_e\partial_r F = \partial_r\partial_e F$, which forces that factor to be proportional to $X$.
--
--   **Formalization Note.** Pairs are two-element finsets, and $\{1, 2\}$ is $\{p_1, p_2\}$. In item 1 the variables $p_1, p_2$ and the pairs need not lie in $V$; only $r \subseteq V$ is required.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.4 (condition 1: 'choose a pair r avoiding {1,2} ∪ e ∪ {a,b}. This excludes at most five variables, so such r exists'; condition 2: 'choose r ∈ (W∖({k}∪{a,b}) choose 2). At most two variables of W are excluded, so the choice exists'), pp.F-60–F-61 (PDF pp.78–79).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_4_avoiding_pairs
    {α : Type} [DecidableEq α] (V : Finset α) (p₁ p₂ : α) :
    (8 ≤ V.card → ∀ e ab : Finset α, e.card = 2 → ab.card = 2 → ¬ Disjoint e {p₁, p₂} →
      ∃ r : Finset α, r ⊆ V ∧ r.card = 2 ∧ Disjoint r ({p₁, p₂} ∪ e ∪ ab)) ∧
    (∀ W : Finset α, 4 ≤ W.card → p₁ ∉ W → p₂ ∉ W → ∀ (k : α) (ab : Finset α), ab.card = 2 →
      ¬ Disjoint ab {p₁, p₂} →
      ∃ r : Finset α, r ⊆ W ∧ r.card = 2 ∧ Disjoint r ({k} ∪ ab)) := by sorry

end FullHolant.Supplement
