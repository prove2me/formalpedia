-- Prove2me | Theorems.hex_da.hex_5c.Thm_QuantumMarginalMonogamy_higuchi_sudbery_quadratic_deficit_small_sum
-- name    : QuantumMarginalMonogamy.higuchi_sudbery_quadratic_deficit_small_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:01:43.350676+00:00
-- url     : https://prove2.me/theorems/da5c6087-6ac3-5730-b814-c912e92dab06
-- title:
--   Higuchi sudbery quadratic deficit small sum: Theorem 3.1(a): Exact quadratic superadditivity deficit on the Higuchi-Sudbery polytope
-- statement:
--   Theorem 3.1(a): Exact quadratic superadditivity deficit on the Higuchi-Sudbery polytope
--       in the small-sum regime S <= s/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.higuchi_sudbery_quadratic_deficit_small_sum` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L205-L220

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.higuchi_sudbery_quadratic_deficit_small_sum
    (s lamK S T2 : Int)
    (hpoly : lamK ≤ S) (hS_half : 2 * S ≤ s) :
    4 * (s * S - T2) - 4 * lamK * (s - lamK)
      = 4 * (S ^ 2 - T2) + 4 * (S - lamK) * (s - S - lamK) ∧
    4 * (S ^ 2 - T2) ≤ 4 * (s * S - T2) - 4 * lamK * (s - lamK) := by sorry
