-- Prove2me | Theorems.hex_96.hex_51.Thm_LefebvreLemmas_alg_normal_order_two_central
-- name    : LefebvreLemmas.alg_normal_order_two_central
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.298359+00:00
-- url     : https://prove2.me/theorems/965133e8-3e6e-5a30-91b3-dc76b8c11bd1
-- title:
--   Normal order two central
-- statement:
--   A normal subgroup of order $2$ is central: if $H \trianglelefteq G$ and $|H| = 2$, then $H \le Z(G)$.
--   (The non-identity element of $H$ is fixed by every conjugation.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard group-theory exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_normal_order_two_central {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal] (hH : Nat.card H = 2) :
    H ≤ Subgroup.center G := by sorry
end LefebvreLemmas
