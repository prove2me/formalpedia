-- Prove2me | Theorems.hex_a8.hex_a7.Thm_LefebvreLemmas_alg_commutator_ne_one
-- name    : LefebvreLemmas.alg_commutator_ne_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:04.960479+00:00
-- url     : https://prove2.me/theorems/a8a737f0-34e7-5da0-bd1d-be15e991985f
-- title:
--   Commutator ne one
-- statement:
--   Let $K$ be a field of characteristic $0$ and $n \ge 1$. For all $A, B \in M_n(K)$ one has
--   $AB - BA \neq I_n$: the identity matrix is never a commutator. (Indeed $\operatorname{tr}(AB-BA)=0$ while $\operatorname{tr} I_n = n \neq 0$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical linear-algebra exercise: the identity is not a commutator of matrices in characteristic 0).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_commutator_ne_one {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) K) : A * B - B * A ≠ 1 := by sorry
end LefebvreLemmas
