-- Prove2me | Theorems.hex_a7.hex_0c.Thm_LefebvreLemmas_alg_det_skew_symmetric_odd
-- name    : LefebvreLemmas.alg_det_skew_symmetric_odd
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:04.953906+00:00
-- url     : https://prove2.me/theorems/a70c0f3c-b326-5e71-a549-ecace0cbfff9
-- title:
--   Det skew symmetric odd
-- statement:
--   Let $K$ be a field with $2 \neq 0$ in $K$, and let $n$ be odd. Every skew-symmetric matrix
--   $A \in M_n(K)$ (i.e. $A^{\mathsf T} = -A$) is singular: $\det A = 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (Jacobi's observation that odd-order skew-symmetric determinants vanish; standard textbook exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_det_skew_symmetric_odd {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : Odd n)
    (A : Matrix (Fin n) (Fin n) K) (hA : A.transpose = -A) : A.det = 0 := by sorry
end LefebvreLemmas
