-- Prove2me | Theorems.hex_78.hex_9d.Thm_Strehler2026_time_reversal_literal_false
-- name    : Strehler2026.time_reversal_literal_false
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:41:17.719108+00:00
-- url     : https://prove2.me/theorems/789dc4e4-ca9f-5ad7-9322-d6deba2c7b67
-- title:
--   Lemma 9 needs the conditions l' <= l, h' <= h used in its proof
-- statement:
--   Without the hypothesis l' <= l, h' <= h used in the proof, the time-reversal statement fails: n = 3, S = [2,3],[1,2],[1,3], one standard move at 2|3.
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Lemma 9 (a wording gap)

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem time_reversal_literal_false :
    ¬ ∀ (n : ℕ) (js : List ℕ) (S T : Position), (∀ A ∈ S, ∀ v ∈ A, 1 ≤ v ∧ v ≤ n) →
      StdRun js S T → StdRun js.reverse (sigma n T) (sigma n S) := by sorry

end Strehler2026
