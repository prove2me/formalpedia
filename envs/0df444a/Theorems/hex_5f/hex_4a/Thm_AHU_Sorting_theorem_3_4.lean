-- Prove2me | Theorems.hex_5f.hex_4a.Thm_AHU_Sorting_theorem_3_4
-- name    : AHU.Sorting.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:55.466831+00:00
-- url     : https://prove2.me/theorems/5f4a40f8-fb5f-5eeb-b01f-836a8a2a3cdd
-- title:
--   Theorem 3.4 — every decision tree that sorts n distinct elements has height at least log₂ n!
-- statement:
--   Any decision tree that sorts $n$ distinct elements has height at least $\log_2 n!$.
--
--   Differences from the source:
--   - encoding: elements $a_1,\dots,a_n$ of a linearly ordered set → inputs `Fin n → α` for every linearly ordered type `α`, leaves labelled by permutations of `Fin n`; reason: 0-based indices; a sorting tree's leaf states an order of the input, as in Fig. 1.18.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 3.4, p. 86

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_8f.hex_c9.Def_AHU_Sorting_Sorts

namespace AHU.Sorting

/-- **Theorem 3.4** (Aho–Hopcroft–Ullman 1974, p. 86). Any decision tree that sorts `n` distinct
elements has height at least `log₂ n!`. -/
theorem theorem_3_4 (n : ℕ) (T : DecisionTree n (Equiv.Perm (Fin n))) (hT : Sorts T) :
    Real.logb 2 (n.factorial : ℝ) ≤ (T.height : ℝ) := by sorry

end AHU.Sorting
