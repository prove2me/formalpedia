-- Prove2me | Theorems.hex_9a.hex_6b.Thm_LefebvreLemmas_alg_constant_row_sum_eigenvalue
-- name    : LefebvreLemmas.alg_constant_row_sum_eigenvalue
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.436659+00:00
-- url     : https://prove2.me/theorems/9a6bc646-d0a0-5886-98cf-c0123aa07de9
-- title:
--   Constant row sum eigenvalue
-- statement:
--   Let $K$ be a field and $A \in M_n(K)$, $n \ge 1$, all of whose row sums equal $s$. Then $s$ is an eigenvalue
--   of $A$: $\det(A - sI) = 0$, the all-ones vector being an eigenvector. (E.g. $1$ is an eigenvalue of every
--   row-stochastic matrix.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise; cf. stochastic matrices).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_constant_row_sum_eigenvalue {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n K) (s : K) (h : ∀ i, ∑ j, A i j = s) : (A - s • (1 : Matrix n n K)).det = 0 := by sorry
end LefebvreLemmas
