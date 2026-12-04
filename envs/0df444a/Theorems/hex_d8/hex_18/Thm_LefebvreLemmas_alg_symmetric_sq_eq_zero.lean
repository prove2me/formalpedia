-- Prove2me | Theorems.hex_d8.hex_18.Thm_LefebvreLemmas_alg_symmetric_sq_eq_zero
-- name    : LefebvreLemmas.alg_symmetric_sq_eq_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.141481+00:00
-- url     : https://prove2.me/theorems/d81884b8-73be-5ace-9f03-b83ba7b61c8b
-- title:
--   Symmetric sq eq zero
-- statement:
--   Let $A$ be a real symmetric matrix with $A^2 = 0$. Then $A = 0$.
--   (Indeed $0 = \operatorname{tr}(A^2) = \operatorname{tr}(AA^{\mathsf T}) = \sum_{i,j} a_{ij}^2$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise: real symmetric nilpotent matrices vanish).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_symmetric_sq_eq_zero {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hsym : A.transpose = A)
    (hA : A * A = 0) : A = 0 := by sorry
end LefebvreLemmas
