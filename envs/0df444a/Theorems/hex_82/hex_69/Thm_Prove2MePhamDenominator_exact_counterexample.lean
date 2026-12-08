-- Prove2me | Theorems.hex_82.hex_69.Thm_Prove2MePhamDenominator_exact_counterexample
-- name    : Prove2MePhamDenominator.exact_counterexample
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:51:58.452194+00:00
-- url     : https://prove2.me/theorems/82695111-39b5-5fd4-a96d-285906a880f7
-- title:
--   The primitive word and the actual limiting series
-- statement:
--   The word 0001001011 has ten distinct cyclic rotations. The limiting series of exact first-entry counts satisfies the displayed polynomial identity with a coprime numerator and denominator of denominator degree five. Every nonzero polynomial denominator for that series has degree at least five. [Original source](https://arxiv.org/html/2208.14496) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pham-denominator-degree/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/DenominatorTheorem.lean)
-- source:
--   Nhung Pham, Limiting behavior in growth of Bulgarian Solitaire orbits, question on reduced denominator degree in §6, https://arxiv.org/html/2208.14496

import Definitions.hex_63.hex_5f.Def_Prove2MePhamDenominator

open Prove2MePhamDenominator

open scoped BigOperators

theorem Prove2MePhamDenominator.exact_counterexample :
    word.length = 10 ∧ RotationsDistinct word ∧
    ∃ H : PowerSeries ℚ, OrbitLevelLimit word H ∧
      (denominator : PowerSeries ℚ)*H=(numerator : PowerSeries ℚ) ∧
      IsCoprime denominator numerator ∧ denominator.natDegree=5 ∧
      ∀ A B : Polynomial ℚ, (B : PowerSeries ℚ)*H=(A : PowerSeries ℚ) →
        B ≠ 0 → 5 ≤ B.natDegree := by sorry
