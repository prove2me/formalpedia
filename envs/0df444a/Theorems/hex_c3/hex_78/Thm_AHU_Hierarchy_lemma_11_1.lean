-- Prove2me | Theorems.hex_c3.hex_78.Thm_AHU_Hierarchy_lemma_11_1
-- name    : AHU.Hierarchy.lemma_11_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:18.021743+00:00
-- url     : https://prove2.me/theorems/c378fbe6-f8ff-5658-99f4-53fa44181286
-- title:
--   Lemma 11.1: yardsticks of length > 2^k denoted by semiextended regular expressions of length O(k²)
-- statement:
--   For every $k\ge1$, there exists a yardstick of length greater than $2^k$ which can be denoted by a semiextended regular expression $R$ such that $|R|\le ck^2$ for some constant $c$ independent of $k$.
--
--   Differences from the source:
--   - encoding: |R|, the length of the expression → ERegex.size, the number of symbol, ε, ∅ and operator occurrences; reason: the written length (with the needed parentheses) is between size/2 and 3·size, so the existential constant c absorbs the difference
--   - encoding: a yardstick CYCLE(x#) over an alphabet Σ ∪ {#} (the proof uses k + 1 symbols a₀, …, a_k) → IsYardstick Y m over a finite type α chosen with k; the semiextended expression is interpreted with Set.univ as alphabet; reason: a semiextended expression has no complement, so its set does not depend on the alphabet; c is quantified before k as in the book
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 11.1, p. 411

import Mathlib
import Definitions.hex_e3.hex_d0.Def_AHU_Hierarchy_ERegex

/-!
Lemma 11.1 — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974),
p. 411.

"For every `k ≥ 1`, there exists a yardstick of length greater than `2^k` which can be denoted by
a semiextended regular expression `R` such that `|R| ≤ ck²` for some constant `c` independent of
`k`."

The constant `c` is quantified before `k`.  The alphabet may depend on `k` (the book's proof uses
`k + 1` symbols `a₀, …, a_k`, with `a_k` as the marker `#`); it is a finite type.  A semiextended
expression has no complement, so its denotation does not depend on the alphabet (`Set.univ`).
-/

namespace AHU.Hierarchy

/-- **Lemma 11.1** (p. 411). -/
theorem lemma_11_1 :
    ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (α : Type) (_ : Fintype α) (Y : Set (List α)) (m : ℕ),
        IsYardstick Y m ∧ 2 ^ k < m ∧
        ∃ R : ERegex α, R.IsSemiextended ∧ R.denote Set.univ = Y ∧ R.size ≤ c * k ^ 2 := by sorry

end AHU.Hierarchy
