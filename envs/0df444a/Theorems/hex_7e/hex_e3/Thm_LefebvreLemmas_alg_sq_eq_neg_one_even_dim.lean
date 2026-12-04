-- Prove2me | Theorems.hex_7e.hex_e3.Thm_LefebvreLemmas_alg_sq_eq_neg_one_even_dim
-- name    : LefebvreLemmas.alg_sq_eq_neg_one_even_dim
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.931718+00:00
-- url     : https://prove2.me/theorems/7ee3cab1-489b-5079-89a1-2b4ec7be315a
-- title:
--   Sq eq neg one even dim
-- statement:
--   If a real $n \times n$ matrix $A$ satisfies $A^2 = -I_n$, then $n$ is even.
--   (Taking determinants, $(\det A)^2 = (-1)^n$, which forces $(-1)^n \ge 0$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical exercise: a real complex structure exists only in even dimension).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_sq_eq_neg_one_even_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A = -1) : Even n := by sorry
end LefebvreLemmas
