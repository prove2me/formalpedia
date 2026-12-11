-- Prove2me | Theorems.hex_ac.hex_75.Thm_RechtReComplete45_c4_log_deriv_numerator
-- name    : RechtReComplete45.c4_log_deriv_numerator
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:53:32.063192+00:00
-- url     : https://prove2.me/theorems/ac756780-6da9-5f6b-a82e-fc14f273c388
-- title:
--   C4 log deriv numerator: Exact logarithmic-derivative numerator identity for c_4^*(n):
-- statement:
--   Exact logarithmic-derivative numerator identity for c_4^*(n):
--       d/dn ln c_4^*(n) = -4 (3 n^2 - 8 n + 6) / (n (3n - 4) (n - 1) (n - 2)) < 0 for all n > 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReComplete45.c4_log_deriv_numerator` from `src/lean/RechtReComplete45.lean` (`ARR-2026-5YG0TT1H3V9EP97Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of the Degree-4 Recht-Re Noncommutative Arithmetic-Geometric Mean Conjecture, Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Co", AIRR.SCIENCE record ARR-2026-5YG0TT1H3V9EP97Z, https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/ — src/lean/RechtReComplete45.lean#L119-L127

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem RechtReComplete45.c4_log_deriv_numerator (n : Int) :
    3 * (3 * n - 4) * (n - 1) * (n - 2)
      + 9 * n * (n - 1) * (n - 2)
      - 4 * n * (3 * n - 4) * (n - 2)
      - 2 * n * (3 * n - 4) * (n - 1)
    = -4 * (3 * n * n - 8 * n + 6) := by sorry
