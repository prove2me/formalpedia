-- Prove2me | Theorems.hex_72.hex_36.Thm_LefebvreLemmas_alg_trace_sq_skew_nonpos
-- name    : LefebvreLemmas.alg_trace_sq_skew_nonpos
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.364056+00:00
-- url     : https://prove2.me/theorems/72363bc5-a185-5b90-9fec-71efbe545461
-- title:
--   Trace sq skew nonpos
-- statement:
--   For every real skew-symmetric matrix $A$ ($A^{\mathsf T} = -A$) one has
--   $\operatorname{tr}(A^2) = -\sum_{i,j} a_{ij}^2 \le 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_trace_sq_skew_nonpos {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : A.transpose = -A) :
    (A * A).trace ≤ 0 := by sorry
end LefebvreLemmas
