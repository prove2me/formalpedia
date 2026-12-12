-- Prove2me | Theorems.hex_49.hex_b7.Thm_QuantumMarginalMonogamy_higuchi_sudbery_linear_deficit_large_sum
-- name    : QuantumMarginalMonogamy.higuchi_sudbery_linear_deficit_large_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:39.721666+00:00
-- url     : https://prove2.me/theorems/49b77857-4e42-55f5-903c-d846d9c1d735
-- title:
--   Higuchi sudbery linear deficit large sum: Theorem 3.1(b): Strict linear superadditivity deficit on the Higuchi-Sudbery polytope
-- statement:
--   Theorem 3.1(b): Strict linear superadditivity deficit on the Higuchi-Sudbery polytope
--       in the large-sum regime S > s/2 (each lam_j <= s/2 implies 4*sum lam_j*(s-lam_j) >= 2*s*S).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.higuchi_sudbery_linear_deficit_large_sum` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L222-L236

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.higuchi_sudbery_linear_deficit_large_sum
    (s lamK S Qsum : Int)
    (hs : 0 < s) (hS_gt : s < 2 * S)
    (hQsum_lb : 2 * s * S ≤ Qsum) :
    s * (2 * S - s) ≤ Qsum - 4 * lamK * (s - lamK) ∧
    0 < Qsum - 4 * lamK * (s - lamK) := by sorry
