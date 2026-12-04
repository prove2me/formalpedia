-- Prove2me | Theorems.hex_64.hex_1e.Thm_LefebvreLemmas_alg_idempotent_sum_orthogonal
-- name    : LefebvreLemmas.alg_idempotent_sum_orthogonal
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.653516+00:00
-- url     : https://prove2.me/theorems/641eed9e-ed55-53f6-9d47-bdb33049a7e6
-- title:
--   Idempotent sum orthogonal
-- statement:
--   Let $R$ be a ring in which $2$ is invertible, and let $e, f \in R$ be idempotents. If $e + f$ is
--   also idempotent, then $e$ and $f$ are orthogonal: $ef = fe = 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard exercise on idempotents and projections).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_idempotent_sum_orthogonal {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (e f : R) (he : e * e = e) (hf : f * f = f)
    (hef : (e + f) * (e + f) = e + f) : e * f = 0 ∧ f * e = 0 := by sorry
end LefebvreLemmas
