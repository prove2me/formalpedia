-- Prove2me | Theorems.hex_7e.hex_39.Thm_LefebvreLemmas_alg_abelian_odd_order_prod_eq_one
-- name    : LefebvreLemmas.alg_abelian_odd_order_prod_eq_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:45.49948+00:00
-- url     : https://prove2.me/theorems/7e393858-16de-5fb4-9cac-fd111bfa6e6a
-- title:
--   Abelian odd order prod eq one
-- statement:
--   In a finite abelian group $G$ of odd order, the product of all elements is the identity:
--   $\prod_{x \in G} x = 1$. (The product $P$ satisfies $P^{-1} = P$, so $P^2 = 1$, and $|G|$ is odd.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (group-theoretic analogue of Wilson's theorem for finite abelian groups).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_abelian_odd_order_prod_eq_one {G : Type*} [CommGroup G] [Fintype G] (hG : Odd (Fintype.card G)) : ∏ x : G, x = 1 := by sorry
end LefebvreLemmas
