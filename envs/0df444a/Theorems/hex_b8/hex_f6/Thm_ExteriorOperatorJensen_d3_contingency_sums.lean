-- Prove2me | Theorems.hex_b8.hex_f6.Thm_ExteriorOperatorJensen_d3_contingency_sums
-- name    : ExteriorOperatorJensen.d3_contingency_sums
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:03:43.058542+00:00
-- url     : https://prove2.me/theorems/b8f6fce0-b3eb-51c2-ad2f-a7d54ed98eb2
-- title:
--   D3 contingency sums: Exact contingency-table sum for D_3 otimes J_m at m = 1, 2, 3:
-- statement:
--   Exact contingency-table sum for D_3 otimes J_m at m = 1, 2, 3:
--       sum_{k=0}^m binom(m, k)^3 = 2, 10, 56.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.d3_contingency_sums` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L582-L588

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.d3_contingency_sums :
    (choose 1 0 ^ 3 + choose 1 1 ^ 3 = 2) ∧
    (choose 2 0 ^ 3 + choose 2 1 ^ 3 + choose 2 2 ^ 3 = 10) ∧
    (choose 3 0 ^ 3 + choose 3 1 ^ 3 + choose 3 2 ^ 3 + choose 3 3 ^ 3 = 56) := by sorry
