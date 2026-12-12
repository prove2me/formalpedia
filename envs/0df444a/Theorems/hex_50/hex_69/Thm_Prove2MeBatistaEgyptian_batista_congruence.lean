-- Prove2me | Theorems.hex_50.hex_69.Thm_Prove2MeBatistaEgyptian_batista_congruence
-- name    : Prove2MeBatistaEgyptian.batista_congruence
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:24.959092+00:00
-- url     : https://prove2.me/theorems/50691f32-bcc2-5760-bead-ca35188f41c7
-- title:
--   Lexicographic optimum uniquely maximizes the final denominator
-- statement:
--   For every positive k not congruent to one modulo five for which a strictly increasing positive denominator triple exists, the lexicographically first such triple has a strictly greater third denominator than each different solution. [Original source](https://oeis.org/A398581) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/batista-egyptian-fractions/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/EgyptianTheorem.lean)
-- source:
--   David Batista, conjecture recorded in OEIS A398581, https://oeis.org/A398581

import Definitions.hex_67.hex_66.Def_Prove2MeBatistaEgyptian

open Prove2MeBatistaEgyptian

open scoped BigOperators

theorem Prove2MeBatistaEgyptian.batista_congruence (k : ℕ) (_hk : 0 < k) (_hmod : k % 5 ≠ 1) (_hs : ∃ t, Solution k t) :
    ∃ best, Solution k best ∧
      (∀ t, Solution k t → best = t ∨ LexLess best t) ∧
      (∀ t, Solution k t → t ≠ best → t.2.2 < best.2.2) := by sorry
