-- Prove2me | Theorems.hex_97.hex_eb.Thm_RechtReComplete45_c5_inf_bracket
-- name    : RechtReComplete45.c5_inf_bracket
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:54:26.2123+00:00
-- url     : https://prove2.me/theorems/97ebb8a0-de47-5b21-b461-468b9810a31a
-- title:
--   C5 inf bracket: Exact minimal polynomial bracket for c_5^*(inf) = (11 + 5*sqrt(5))/64 in (1/3, 7/20):
-- statement:
--   Exact minimal polynomial bracket for c_5^*(inf) = (11 + 5*sqrt(5))/64 in (1/3, 7/20):
--       1024 x^2 - 352 x - 1 = 0 has positive root (11 + 5*sqrt(5))/64.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReComplete45.c5_inf_bracket` from `src/lean/RechtReComplete45.lean` (`ARR-2026-5YG0TT1H3V9EP97Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of the Degree-4 Recht-Re Noncommutative Arithmetic-Geometric Mean Conjecture, Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Co", AIRR.SCIENCE record ARR-2026-5YG0TT1H3V9EP97Z, https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/ — src/lean/RechtReComplete45.lean#L212-L216

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem RechtReComplete45.c5_inf_bracket :
    ((1024 : Int) * (1 * 1) - 352 * (1 * 3) - (3 * 3) < 0) ∧
    ((1024 : Int) * (7 * 7) - 352 * (7 * 20) - (20 * 20) > 0) := by sorry
