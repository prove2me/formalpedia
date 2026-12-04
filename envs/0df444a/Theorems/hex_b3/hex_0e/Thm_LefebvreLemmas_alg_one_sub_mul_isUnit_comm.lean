-- Prove2me | Theorems.hex_b3.hex_0e.Thm_LefebvreLemmas_alg_one_sub_mul_isUnit_comm
-- name    : LefebvreLemmas.alg_one_sub_mul_isUnit_comm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.483728+00:00
-- url     : https://prove2.me/theorems/b30e8ca3-f423-5a9e-b16c-8b94819b0c98
-- title:
--   One sub mul isunit comm
-- statement:
--   Let $R$ be a ring and $a, b \in R$. If $1 - ab$ is invertible, then so is $1 - ba$, with
--   $(1 - ba)^{-1} = 1 + b(1 - ab)^{-1}a$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore: Jacobson's lemma on 1 - ab and 1 - ba (classical ring-theory exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_one_sub_mul_isUnit_comm {R : Type*} [Ring R] (a b : R) (h : IsUnit (1 - a * b)) : IsUnit (1 - b * a) := by sorry
end LefebvreLemmas
