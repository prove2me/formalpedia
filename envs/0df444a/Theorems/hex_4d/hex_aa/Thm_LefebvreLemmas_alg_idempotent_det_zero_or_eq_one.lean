-- Prove2me | Theorems.hex_4d.hex_aa.Thm_LefebvreLemmas_alg_idempotent_det_zero_or_eq_one
-- name    : LefebvreLemmas.alg_idempotent_det_zero_or_eq_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.816802+00:00
-- url     : https://prove2.me/theorems/4daae934-f35f-50ba-85e8-fcd4493474c3
-- title:
--   Idempotent det zero or eq one
-- statement:
--   Let $K$ be a field and $A \in M_n(K)$ an idempotent matrix ($A^2 = A$). Then either $A$ is
--   singular ($\det A = 0$) or $A = I_n$: the only invertible idempotent is the identity.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise on idempotent matrices).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_idempotent_det_zero_or_eq_one {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : A * A = A) : A.det = 0 ∨ A = 1 := by sorry
end LefebvreLemmas
