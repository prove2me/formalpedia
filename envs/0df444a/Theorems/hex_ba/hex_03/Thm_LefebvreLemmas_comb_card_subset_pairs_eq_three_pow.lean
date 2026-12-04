-- Prove2me | Theorems.hex_ba.hex_03.Thm_LefebvreLemmas_comb_card_subset_pairs_eq_three_pow
-- name    : LefebvreLemmas.comb_card_subset_pairs_eq_three_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:04.066784+00:00
-- url     : https://prove2.me/theorems/ba032db0-fff1-5b46-8a1d-a60eacdaf67a
-- title:
--   Pairs subset three pow
-- statement:
--   For every $n$, the number of pairs $(A,B)$ of subsets of an $n$-element set with $A \subseteq B$ is $3^{n}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_card_subset_pairs_eq_three_pow (n : ℕ) :
    (Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card = 3 ^ n := by sorry
end LefebvreLemmas
