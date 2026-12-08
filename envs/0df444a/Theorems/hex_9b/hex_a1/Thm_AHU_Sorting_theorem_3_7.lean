-- Prove2me | Theorems.hex_9b.hex_a1.Thm_AHU_Sorting_theorem_3_7
-- name    : AHU.Sorting.theorem_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:09.846476+00:00
-- url     : https://prove2.me/theorems/9ba11401-56fd-5254-b771-7c4e72eb2715
-- title:
--   Theorem 3.7 — under equally likely input permutations every sorting decision tree has expected depth at least log₂ n!
-- statement:
--   On the assumption that all permutations of a sequence of $n$ elements are equally likely to appear as input, any decision tree that sorts $n$ elements has an expected depth of at least $\log_2 n!$. That is, for every decision tree $T$ that sorts $n$ distinct elements and every sequence $b_1,\dots,b_n$ of distinct elements of a linearly ordered set, $\sum_i p_i d_i\ge\log_2 n!$, where $p_i$ is the probability that the $i$th leaf is reached when the input is a uniformly random permutation of $b$ and $d_i$ is the depth of that leaf.
--
--   Differences from the source:
--   - encoding: the sequence of $n$ elements and its $n!$ equally likely permutations → an injective $b$ : `Fin n → α` and the inputs $b\circ\pi$, $\pi$ a permutation of `Fin n`, each with probability $1/n!$; reason: 0-based indices; the elements are distinct by the standing assumption of §3.3 (p. 86, "Assume that there are $n$ distinct elements"), so the $n!$ permutations are $n!$ distinct inputs; same distribution.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 3.7, p. 92

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_8f.hex_c9.Def_AHU_Sorting_Sorts
import Definitions.hex_43.hex_c3.Def_AHU_Sorting_DecisionTree_expectedDepth

namespace AHU.Sorting

/-- **Theorem 3.7** (Aho–Hopcroft–Ullman 1974, p. 92). On the assumption that all permutations of
a sequence of `n` elements are equally likely to appear as input, any decision tree that sorts `n`
elements has an expected depth of at least `log₂ n!`.

The sequence is `b` (distinct elements of a linearly ordered set); the inputs are its `n!`
permutations `b ∘ π`, each with probability `1/n!`. -/
theorem theorem_3_7 (n : ℕ) (T : DecisionTree n (Equiv.Perm (Fin n))) (hT : Sorts T)
    {α : Type} [LinearOrder α] (b : Fin n → α) (hb : Function.Injective b) :
    Real.logb 2 (n.factorial : ℝ) ≤ T.expectedDepth b := by sorry

end AHU.Sorting
