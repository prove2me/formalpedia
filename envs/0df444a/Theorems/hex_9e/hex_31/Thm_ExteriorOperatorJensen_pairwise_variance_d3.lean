-- Prove2me | Theorems.hex_9e.hex_31.Thm_ExteriorOperatorJensen_pairwise_variance_d3
-- name    : ExteriorOperatorJensen.pairwise_variance_d3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:01:41.604161+00:00
-- url     : https://prove2.me/theorems/9e317806-2baf-5048-8946-df27fa3a1101
-- title:
--   Pairwise variance d3: Exact pairwise-sum variance identity used in the Schur-Ostrowski line integration:
-- statement:
--   Exact pairwise-sum variance identity used in the Schur-Ostrowski line integration:
--       sum_{i,j=1}^3 (a_i - a_j)^2 = 6 * sum_{i=1}^3 (a_i - r/3)^2 (cleared by 3^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.pairwise_variance_d3` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L155-L195

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.pairwise_variance_d3 (a1 a2 a3 r : Int) (hsum : a1 + a2 + a3 = r) :
    9 * ((a1 - a2) * (a1 - a2) + (a2 - a3) * (a2 - a3) + (a3 - a1) * (a3 - a1))
    = 3 * ((3 * a1 - r) * (3 * a1 - r) + (3 * a2 - r) * (3 * a2 - r) + (3 * a3 - r) * (3 * a3 - r)) := by sorry
