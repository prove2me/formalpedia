-- Prove2me | Theorems.hex_7b.hex_71.Thm_PvsNP_low_weight_characters_le_anchors
-- name    : PvsNP.low_weight_characters_le_anchors
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:04:45.193935+00:00
-- url     : https://prove2.me/theorems/7b715fe9-9231-4db3-b1af-05458f3b51a1
-- title:
--   Binary Rao bound from balanced parity characters
-- statement:
--   Let a nonempty finite set of samples carry signs on a finite set of positions. Assume every nonempty product of at most twice the prescribed radius of signs sums to zero over the samples. Then the number of position subsets of size at most that radius is at most the number of samples.
-- source:
--   C. R. Rao, Factorial Experiments Derivable from Combinatorial Arrangements of Arrays (1947), even-strength binary support bound in character form. https://doi.org/10.2307/2983576

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

theorem PvsNP.low_weight_characters_le_anchors {Position Sample : Type*}
    [Fintype Position] [Fintype Sample] [Nonempty Sample] (radius : ℕ)
    (value : Sample → Position → ℚ) (sign : ∀ a p, value a p * value a p = 1)
    (balance : ∀ s : Finset Position, s.Nonempty → s.card ≤ 2 * radius →
      (∑ a : Sample, ∏ p ∈ s, value a p) = 0) :
    Nat.card {s : Finset Position // s.card ≤ radius} ≤ Fintype.card Sample := by sorry
