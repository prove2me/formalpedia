-- Prove2me | Theorems.hex_78.hex_34.Thm_LefebvreLemmas_alg_rank_one_sq_eq_trace_smul
-- name    : LefebvreLemmas.alg_rank_one_sq_eq_trace_smul
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.851961+00:00
-- url     : https://prove2.me/theorems/7834fa1a-eb78-5a4c-8a65-b081010aa5f0
-- title:
--   Rank one sq eq trace smul
-- statement:
--   Over a commutative ring, every rank-one matrix $A = uv^{\mathsf T}$ satisfies $A^2 = \operatorname{tr}(A)\,A$,
--   where $\operatorname{tr}(A) = v^{\mathsf T}u$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard identity for rank-one matrices).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_rank_one_sq_eq_trace_smul {R : Type*} [CommRing R] {n : Type*} [Fintype n] (u v : n → R) :
    Matrix.vecMulVec u v * Matrix.vecMulVec u v
      = (Matrix.vecMulVec u v).trace • Matrix.vecMulVec u v := by sorry
end LefebvreLemmas
