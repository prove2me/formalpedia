-- Prove2me | Theorems.hex_86.hex_f3.Thm_PvsNP_distinct_delimiter_gaps_le_grammar_size
-- name    : PvsNP.distinct_delimiter_gaps_le_grammar_size
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T01:39:47.175085+00:00
-- url     : https://prove2.me/theorems/86f3bf0e-b622-5774-8c12-f47953cc0b41
-- title:
--   Distinct lengths between consecutive delimiters bound straight-line grammar size
-- statement:
--   Let a binary straight-line grammar have $g$ rules. Each rule is a terminal of length at most one or concatenates two earlier rules. For a set of lengths $G$, suppose that the root expansion contains the factor $1 0^n 1$ for every $n\in G$. Then $|G|\leq g$. The lengths may differ, so the bound applies even when repeating blocks of one symbol have many different lengths.
-- source:
--   A variable-gap adaptation of the boundary-counting argument in Charikar et al., The Smallest Grammar Problem, IEEE Transactions on Information Theory 51(7), 2005, Lemma 3 (the mk lemma), https://web.cs.ucla.edu/~sahai/work/web/2005%20Publications/TransOnInfoTheory2005.pdf#page=4 .

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix

theorem PvsNP.distinct_delimiter_gaps_le_grammar_size (g : ℕ)
    (expand : Fin g → List Bool) (leftChild rightChild : Fin g → Fin g)
    (rule : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i))
    (root : Fin g) (gaps : Finset ℕ)
    (contains : ∀ n ∈ gaps, (true :: (List.replicate n false ++ [true])) <:+: expand root) :
    gaps.card ≤ g := by sorry
