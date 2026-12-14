-- Prove2me | Theorems.hex_b2.hex_43.Thm_AHU_Matrix_theorem_6_1
-- name    : AHU.Matrix.theorem_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:28.138906+00:00
-- url     : https://prove2.me/theorems/b243deae-3f24-5f7f-af80-9f65f375bc91
-- title:
--   Theorem 6.1 — n × n matrices over any ring can be multiplied in O(n^{log 7}) arithmetic operations
-- statement:
--   Two $n\times n$ matrices with elements from an arbitrary ring can be multiplied in $O(n^{\log 7})$ arithmetic operations ($\log$ to base $2$): there is a constant $C>0$ such that for every $n\ge 1$ some well-formed straight-line computation with at most $C\,n^{\log_2 7}$ additions, subtractions and multiplications outputs the entries of $AB$ for every ring $R$ and all $n\times n$ matrices $A,B$ over $R$.
--
--   Differences from the source:
--   - encoding: O(n^{log 7}) arithmetic operations → ∃ C > 0, ∀ n ≥ 1, opCount ≤ C · n^{log₂ 7}; reason: C is fixed before n (and before the ring); for n ≥ 1 this is equivalent to the O-bound, since n^{log₂ 7} ≥ 1 absorbs finitely many small n; the book's proof concludes 'T(n) is O(n^{log 7}) for all n ≥ 1'
--   - generalization: for an arbitrary ring → one computation for each n, correct over every ring; reason: the recursive Strassen computation does not depend on the ring; the uniform statement implies the statement for each ring
--   - encoding: arithmetic operations → instructions +, −, × of a StraightLineProgram without constants; rings R : Type; reason: the straight-line model in which the proof counts T(n)
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 6.1, p. 231

import Mathlib
import Definitions.hex_e8.hex_80.Def_AHU_Matrix_StraightLineProgram

namespace AHU.Matrix

/-- Theorem 6.1 (p. 231), Aho, Hopcroft & Ullman (1974): two `n × n` matrices with elements from
an arbitrary ring can be multiplied in `O(n^{log 7})` arithmetic operations (`log` to base 2).
There is one constant `C` such that for every `n ≥ 1` some straight-line computation multiplies
`n × n` matrices over every ring with at most `C · n^{log₂ 7}` additions, subtractions and
multiplications. -/
theorem theorem_6_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ π : StraightLineProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (Fin n × Fin n),
        ComputesProduct n π ∧ (π.opCount : ℝ) ≤ C * (n : ℝ) ^ Real.logb 2 7 := by sorry

end AHU.Matrix
