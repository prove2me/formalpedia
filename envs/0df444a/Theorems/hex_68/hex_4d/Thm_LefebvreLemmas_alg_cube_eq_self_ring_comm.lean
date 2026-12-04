-- Prove2me | Theorems.hex_68.hex_4d.Thm_LefebvreLemmas_alg_cube_eq_self_ring_comm
-- name    : LefebvreLemmas.alg_cube_eq_self_ring_comm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.361211+00:00
-- url     : https://prove2.me/theorems/684d0673-b0f2-5f0c-8d26-cd9d91f6a9ff
-- title:
--   Cube eq self ring comm
-- statement:
--   Let $R$ be a ring with identity in which $x^3 = x$ for every $x \in R$. Then $R$ is commutative.
--   (The proof: $R$ has no nonzero nilpotents, so idempotents such as $x^2$ are central; then $2x = (x+1)^2 - x^2 - 1$
--   and $3x = -3x^2$ are central, hence so is $x = 3x - 2x$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Special case n = 3 of Jacobson's commutativity theorem: N. Jacobson, "Structure theory for algebraic algebras of bounded degree", Annals of Mathematics 46 (1945), 695-707. The elementary argument for x^3 = x is a classical exercise.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_cube_eq_self_ring_comm {R : Type*} [Ring R] (h : ∀ x : R, x ^ 3 = x) (a b : R) : a * b = b * a := by sorry
end LefebvreLemmas
