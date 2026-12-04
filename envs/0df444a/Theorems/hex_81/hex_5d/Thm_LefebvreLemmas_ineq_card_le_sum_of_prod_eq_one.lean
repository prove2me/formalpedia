-- Prove2me | Theorems.hex_81.hex_5d.Thm_LefebvreLemmas_ineq_card_le_sum_of_prod_eq_one
-- name    : LefebvreLemmas.ineq_card_le_sum_of_prod_eq_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.787764+00:00
-- url     : https://prove2.me/theorems/815d99cf-b687-5b92-aede-cace48fcb4b1
-- title:
--   Amgm prod one
-- statement:
--   Let $s$ be a finite index set and $x_i > 0$ for $i \in s$ with $\prod_{i \in s} x_i = 1$. Then
--   $$|s| \le \sum_{i \in s} x_i.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (corollary of the AM-GM inequality).

import Mathlib
set_option autoImplicit false
universe u

namespace LefebvreLemmas

theorem ineq_card_le_sum_of_prod_eq_one {ι : Type u} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 < x i)
    (hprod : ∏ i ∈ s, x i = 1) : (s.card : ℝ) ≤ ∑ i ∈ s, x i := by sorry

end LefebvreLemmas
