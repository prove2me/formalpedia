-- Prove2me | Theorems.hex_75.hex_af.Thm_LefebvreLemmas_alg_mul_eq_add_imp_comm
-- name    : LefebvreLemmas.alg_mul_eq_add_imp_comm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.152479+00:00
-- url     : https://prove2.me/theorems/75afe631-6bef-5c8f-bc11-2d396d6e4f2f
-- title:
--   Mul eq add imp comm
-- statement:
--   Let $R$ be a commutative ring and $A, B$ square matrices over $R$. If $AB = A + B$, then
--   $AB = BA$. (Indeed $(A - I)(B - I) = I$, so $B - I$ is a two-sided inverse of $A - I$, giving $BA = A + B$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical exercise; appears e.g. as a Putnam-style problem on matrices with AB = A + B).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_mul_eq_add_imp_comm {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) (h : A * B = A + B) : A * B = B * A := by sorry
end LefebvreLemmas
