-- Prove2me | Theorems.hex_55.hex_b2.Thm_JezernikReineke2026_fib_condition_fails
-- name    : JezernikReineke2026.fib_condition_fails
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:15.212435+00:00
-- url     : https://prove2.me/theorems/55b229a9-7a23-595f-bc08-8c571d35f36c
-- title:
--   Section 3.4: d {eps d} <= 1/sqrt 5 along Fibonacci dimensions
-- statement:
--   For j >= 1, d = F_{2j}: d {eps_opt d} <= 1/sqrt 5, so the condition of Theorem 3.4 fails along n_j = 2 F_{2j}.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem fib_condition_fails (j : ℕ) (hj : 1 ≤ j) :
    (Nat.fib (2 * j) : ℝ) * Int.fract (epsOpt 2 * Nat.fib (2 * j)) ≤ 1 / Real.sqrt 5 := by
  sorry

end JezernikReineke2026
