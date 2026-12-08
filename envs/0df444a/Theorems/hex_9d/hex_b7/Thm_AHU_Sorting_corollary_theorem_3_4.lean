-- Prove2me | Theorems.hex_9d.hex_b7.Thm_AHU_Sorting_corollary_theorem_3_4
-- name    : AHU.Sorting.corollary_theorem_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:39.264555+00:00
-- url     : https://prove2.me/theorems/9db75c11-9697-590c-8637-29695350e72f
-- title:
--   Corollary to Theorem 3.4 — comparison sorting needs at least c n log₂ n comparisons for some c > 0 and all large n
-- statement:
--   Any algorithm for sorting by comparisons requires at least $cn\log_2 n$ comparisons to sort $n$ elements for some $c>0$ and sufficiently large $n$: there exist $c>0$ and $N$ such that for every $n\ge N$ and every decision tree that sorts $n$ elements there is an input of $n$ distinct elements on which the tree makes at least $cn\log_2 n$ comparisons.
--
--   Differences from the source:
--   - encoding: an algorithm that sorts by comparisons → a decision tree that sorts $n$ elements (the book's representation, p. 86); the hard input is an arrangement of $0,\dots,n-1$ (a permutation of `Fin n`); reason: the book represents comparison sorts by decision trees, and the number of comparisons on an input is the depth of the leaf reached.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Corollary to Theorem 3.4, p. 87

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_8f.hex_c9.Def_AHU_Sorting_Sorts

namespace AHU.Sorting

/-- **Corollary to Theorem 3.4** (Aho–Hopcroft–Ullman 1974, p. 87). Any algorithm for sorting by
comparisons requires at least `c n log₂ n` comparisons to sort `n` elements for some `c > 0` and
sufficiently large `n`: there are `c > 0` and `N` such that for every `n ≥ N`, every decision tree
that sorts `n` elements makes at least `c n log₂ n` comparisons on some input (here an input
ordered as a permutation `π` of `{0, …, n-1}`). -/
theorem corollary_theorem_3_4 :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ T : DecisionTree n (Equiv.Perm (Fin n)), Sorts T →
        ∃ π : Equiv.Perm (Fin n),
          c * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (T.depthOn (fun i => π i) : ℝ) := by sorry

end AHU.Sorting
