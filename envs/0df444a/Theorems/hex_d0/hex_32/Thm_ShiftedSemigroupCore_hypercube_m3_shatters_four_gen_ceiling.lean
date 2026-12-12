-- Prove2me | Theorems.hex_d0.hex_32.Thm_ShiftedSemigroupCore_hypercube_m3_shatters_four_gen_ceiling
-- name    : ShiftedSemigroupCore.hypercube_m3_shatters_four_gen_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:50:56.745897+00:00
-- url     : https://prove2.me/theorems/d032660f-7ba1-5fec-a066-bb1fac349f82
-- title:
--   Hypercube m3 shatters four gen ceiling: **Theorem 4.1(d) (Shattering the 4-Generator Ceiling at $m = 3, d \ge 5$):**
-- statement:
--   **Theorem 4.1(d) (Shattering the 4-Generator Ceiling at $m = 3, d \ge 5$):**
--       For every $d \ge 5$, $d^3 - (d - 1)^3 > 2(d^2 + d + 1) - 3$
--       (first achieved at $A_{3, 5}$ with $c = 31$, $|\mathrm{Peak}| = 30 > 28$, $t = 61 > 59$,
--       and exceeding $2c$ itself for all $d \ge 6$, starting at $A_{3, 6}$ with $c = 43, t = 91 > 86$).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.hypercube_m3_shatters_four_gen_ceiling` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L665-L696

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.hypercube_m3_shatters_four_gen_ceiling (d : Nat) (hd : 5 ≤ d) :
    2 * (d ^ 2 + d + 1) - 3 < d ^ 3 - (d - 1) ^ 3 := by sorry
