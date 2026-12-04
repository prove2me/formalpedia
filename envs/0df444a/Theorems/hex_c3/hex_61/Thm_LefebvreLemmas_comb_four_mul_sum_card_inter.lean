-- Prove2me | Theorems.hex_c3.hex_61.Thm_LefebvreLemmas_comb_four_mul_sum_card_inter
-- name    : LefebvreLemmas.comb_four_mul_sum_card_inter
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:24.895486+00:00
-- url     : https://prove2.me/theorems/c361b060-f39d-5abf-ae6d-5afa5bf75a79
-- title:
--   Sum card inter pairs
-- statement:
--   For every $n$, summing over all pairs $(A,B)$ of subsets of an $n$-element set, $\displaystyle 4\sum_{A,B}|A\cap B| = n\,4^{n}$, i.e. $\sum_{A,B}|A\cap B| = n\,4^{n-1}$ for $n\ge1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_four_mul_sum_card_inter (n : ℕ) :
    4 * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), (A ∩ B).card = n * 4 ^ n := by sorry
end LefebvreLemmas
