-- Prove2me | Theorems.hex_74.hex_56.Thm_FullHolant_Supplement_lemma_F_6_14_parity_pairs
-- name    : FullHolant.Supplement.lemma_F_6_14_parity_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:31:04.980128+00:00
-- url     : https://prove2.me/theorems/7456a2bc-5f33-51d6-a167-bc8107004b7d
-- title:
--   Lemma F.6.14 (parity pairs) — strings of opposite parity share an equal-bit pair, and deleting it keeps parity
-- statement:
--   For a binary string $x$ write $\operatorname{wt}(x)$ for its Hamming weight.
--
--   1. **Arity four.** If $x, y \in \mathbb F_2^4$ have weights of opposite parity, then there are positions $i \ne j$ with $(x_i, y_i) = (x_j, y_j)$.
--   2. **Arity at least five.** For $n \ge 5$, any two strings $x, y \in \mathbb F_2^n$ have positions $i \ne j$ with $(x_i, y_i) = (x_j, y_j)$.
--   3. **Deleting an equal pair keeps parity.** If $i \ne j$ and $x_i = x_j$, then the weight of $x$ restricted to the other $n-2$ positions has the same parity as $\operatorname{wt}(x)$.
--
--   In the proof of Lemma F.6.14 (Walsh parity from contractions), items 1–3 show that two supported strings of opposite parity would survive, with opposite parities, in a single equal-bit slice obtained by deleting a pair. This contradicts the single parity of every equal-bit slice, so the whole Walsh support has one parity.
--
--   **Formalization Note.** Strings are `Fin n → Bool`, and weights are cardinalities of the sets of `true` coordinates. Item 1 is checked by exhaustive kernel computation. Item 2 is the pigeonhole principle for the map $k \mapsto (x_k, y_k)$ into the four-element set $\mathbb F_2^2$. It covers the paper's arity-at-least-six case.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.14 ('For two supported strings x, y of opposite parity, there are positions i ≠ j with (x_i, y_i) = (x_j, y_j), unless the four pairs (x_k, y_k), k ∈ [4], exhaust F_2^2. In the latter case both strings have weight two, contradicting their opposite parities. In the former case, deleting positions i, j contradicts the parity of the equal-bit slices' and, at arity at least six, 'two supported strings x, y of opposite parity ... have positions i ≠ j with (x_i, y_i) = (x_j, y_j) ... Deleting the chosen pair preserves their opposite parities'), p.F-38 (PDF p.56).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_14_parity_pairs :
    (∀ x y : Fin 4 → Bool,
      (Even (Finset.univ.filter (fun k => x k = true)).card ↔
        ¬ Even (Finset.univ.filter (fun k => y k = true)).card) →
      ∃ i j : Fin 4, i ≠ j ∧ x i = x j ∧ y i = y j) ∧
    (∀ (n : ℕ), 5 ≤ n → ∀ x y : Fin n → Bool, ∃ i j : Fin n, i ≠ j ∧ x i = x j ∧ y i = y j) ∧
    (∀ (n : ℕ) (x : Fin n → Bool) (i j : Fin n), i ≠ j → x i = x j →
      (Even ((Finset.univ \ {i, j}).filter (fun k => x k = true)).card ↔
        Even (Finset.univ.filter (fun k => x k = true)).card)) := by sorry

end FullHolant.Supplement
