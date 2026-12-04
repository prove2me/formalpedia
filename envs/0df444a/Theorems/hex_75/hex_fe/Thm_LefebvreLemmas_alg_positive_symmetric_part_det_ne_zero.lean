-- Prove2me | Theorems.hex_75.hex_fe.Thm_LefebvreLemmas_alg_positive_symmetric_part_det_ne_zero
-- name    : LefebvreLemmas.alg_positive_symmetric_part_det_ne_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.634788+00:00
-- url     : https://prove2.me/theorems/75fea914-5d7f-5a38-8e08-7b578a5589ae
-- title:
--   Positive symmetric part det ne zero
-- statement:
--   Let $A$ be a real square matrix whose symmetric part is positive definite, i.e.
--   $v^{\mathsf T}(A + A^{\mathsf T})v > 0$ for all $v \neq 0$. Then $A$ is invertible ($\det A \neq 0$).
--   (If $Av = 0$ then $v^{\mathsf T}(A + A^{\mathsf T})v = 2\,v^{\mathsf T}Av = 0$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise; cf. the invertibility of positive-real / accretive matrices).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_positive_symmetric_part_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∀ v : n → ℝ, v ≠ 0 → 0 < dotProduct v ((A + A.transpose).mulVec v)) : A.det ≠ 0 := by sorry
end LefebvreLemmas
