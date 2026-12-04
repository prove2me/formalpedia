-- Prove2me | Theorems.hex_9e.hex_cb.Thm_LefebvreLemmas_ineq_hasSum_one_div_succ_mul_succ_succ
-- name    : LefebvreLemmas.ineq_hasSum_one_div_succ_mul_succ_succ
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:22.422653+00:00
-- url     : https://prove2.me/theorems/9ecb81ca-ab69-57f2-981d-7a94264e601c
-- title:
--   Telescoping hassum
-- statement:
--   $$\sum_{n=0}^{\infty} \frac{1}{(n+1)(n+2)} = 1,$$
--   as a convergent series of reals (the partial sums equal $1 - \tfrac{1}{N+1}$).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (Mengoli telescoping series).

import Mathlib
set_option autoImplicit false
open Filter Topology

namespace LefebvreLemmas

theorem ineq_hasSum_one_div_succ_mul_succ_succ : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by sorry

end LefebvreLemmas
