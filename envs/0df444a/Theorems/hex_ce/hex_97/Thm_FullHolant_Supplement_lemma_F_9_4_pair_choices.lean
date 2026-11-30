-- Prove2me | Theorems.hex_ce.hex_97.Thm_FullHolant_Supplement_lemma_F_9_4_pair_choices
-- name    : FullHolant.Supplement.lemma_F_9_4_pair_choices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:27.377436+00:00
-- url     : https://prove2.me/theorems/ce971843-8e9d-5ce1-b422-fe211034ab5f
-- title:
--   Lemma F.9.4 — existence of the auxiliary pairs $r$ (at most five excluded variables; at most two excluded from $W$)
-- statement:
--   Let $V$ be a set of $n$ variables.
--
--   1. **Avoiding a small set.** If $S \subseteq V$ and $|S| + 2 \le n$, then some pair $r \subseteq V$ is disjoint from $S$.
--   2. **Condition 1 of Lemma F.9.4.** Let $n \ge 8$, and let $P = \{1,2\}$, $e$ and $\{a, b\}$ be pairs with $e \cap P \neq \emptyset$. Then $|P \cup e \cup \{a,b\}| \le 5$, so there is a pair
--   $$r \subseteq V \setminus \bigl(\{1,2\} \cup e \cup \{a,b\}\bigr).$$
--   3. **Condition 2 of Lemma F.9.4.** Let $W \subseteq V$ with $|W| \ge 4$, let $k$ be a variable, and let $\{a, b\}$ be a pair with at least one element outside $W$ (because $\{a,b\}$ meets $\{1,2\}$). Then at most two variables of $W$ lie in $\{k\} \cup \{a,b\}$, and there is a pair
--   $$r \subseteq W \setminus \bigl(\{k\} \cup \{a,b\}\bigr).$$
--
--   In the proof of Lemma F.9.4, the pair $r$ is used in the commutation identity $\partial_e\partial_r F = \partial_r\partial_e F \neq 0$ (F.39). Because $r$ avoids both the deleted pair $e$ and the factor's variables $a, b$, the binary factor survives the double contraction and is therefore proportional to $X$. This lemma supplies the counting that guarantees such an $r$ exists.
--
--   **Formalization Note.** Variables are `Fin n`, and pairs are two-element `Finset`s. In item 3, $k$ need not lie in $W$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.4 ('For each binary factor on variables a, b, choose a pair r avoiding {1,2} ∪ e ∪ {a,b}. This excludes at most five variables, so such an r exists' and, for e = {i,k} or {j,k} with k ∈ W, 'Otherwise choose r ∈ (W \ ({k} ∪ {a,b}) choose 2). At most two variables of W are excluded, so the choice exists'), p.F-61 (PDF p.79).

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace FullHolant.Supplement

theorem lemma_F_9_4_pair_choices :
    (∀ (n : ℕ) (S : Finset (Fin n)), S.card + 2 ≤ n →
      ∃ r : Finset (Fin n), r.card = 2 ∧ Disjoint r S) ∧
    (∀ (n : ℕ), 8 ≤ n → ∀ (P e ab : Finset (Fin n)), P.card = 2 → e.card = 2 → ab.card = 2 →
      (P ∩ e).Nonempty →
      ∃ r : Finset (Fin n), r.card = 2 ∧ Disjoint r (P ∪ e ∪ ab)) ∧
    (∀ (n : ℕ) (W ab : Finset (Fin n)) (k : Fin n), 4 ≤ W.card → ab.card = 2 →
      (∃ c ∈ ab, c ∉ W) →
      ∃ r : Finset (Fin n), r.card = 2 ∧ r ⊆ W \ (insert k ab)) := by sorry

end FullHolant.Supplement
