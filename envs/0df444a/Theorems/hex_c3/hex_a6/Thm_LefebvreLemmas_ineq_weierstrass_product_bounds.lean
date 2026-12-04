-- Prove2me | Theorems.hex_c3.hex_a6.Thm_LefebvreLemmas_ineq_weierstrass_product_bounds
-- name    : LefebvreLemmas.ineq_weierstrass_product_bounds
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:57.313701+00:00
-- url     : https://prove2.me/theorems/c3a66232-897d-512e-9617-7abecca5e0c1
-- title:
--   Weierstrass product
-- statement:
--   Let $s$ be a finite index set and $a_i \in [0,1]$ for $i \in s$. Then
--   $$1 - \sum_{i \in s} a_i \;\le\; \prod_{i \in s} (1 - a_i) \;\le\; \exp\Big(-\sum_{i \in s} a_i\Big).$$
--   (Weierstrass product inequality, with the exponential upper bound.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Weierstrass product inequality. Classical; folklore.

import Mathlib
set_option autoImplicit false
universe u

namespace LefebvreLemmas

theorem ineq_weierstrass_product_bounds {ι : Type u} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) ∧
      ∏ i ∈ s, (1 - a i) ≤ Real.exp (-∑ i ∈ s, a i) := by sorry

end LefebvreLemmas
