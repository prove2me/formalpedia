-- Prove2me | Theorems.hex_d0.hex_dc.Thm_LefebvreLemmas_alg_two_by_two_nilpotent_sq_zero
-- name    : LefebvreLemmas.alg_two_by_two_nilpotent_sq_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.590111+00:00
-- url     : https://prove2.me/theorems/d0dc335a-8b8f-549b-bc15-2d7e9adca15e
-- title:
--   Two by two nilpotent sq zero
-- statement:
--   Let $K$ be a field. Every nilpotent $2 \times 2$ matrix $A$ over $K$ (i.e. $A^k = 0$ for some $k$) already
--   satisfies $A^2 = 0$. (By Cayley–Hamilton, $\det A = 0$ gives $A^2 = (\operatorname{tr} A)A$, so $A^{m+1} = (\operatorname{tr} A)^m A$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (the 2x2 case of the fact that an n x n nilpotent matrix satisfies A^n = 0).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_two_by_two_nilpotent_sq_zero {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (k : ℕ) (hk : A ^ k = 0) :
    A * A = 0 := by sorry
end LefebvreLemmas
