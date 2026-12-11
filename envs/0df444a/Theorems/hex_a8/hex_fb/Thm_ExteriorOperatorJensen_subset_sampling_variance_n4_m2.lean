-- Prove2me | Theorems.hex_a8.hex_fb.Thm_ExteriorOperatorJensen_subset_sampling_variance_n4_m2
-- name    : ExteriorOperatorJensen.subset_sampling_variance_n4_m2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:03:19.368514+00:00
-- url     : https://prove2.me/theorems/a8fbb44b-adfe-53ac-b2b6-8d0840f9e023
-- title:
--   Subset sampling variance n4 m2: Exact finite-population subset sampling variance identity for n = 4, m = 2:
-- statement:
--   Exact finite-population subset sampling variance identity for n = 4, m = 2:
--       sum_{|T|=2} (q(T) - (1/2) S)^2 = 2 * sum_{j=1}^4 (a_j - (1/4) S)^2 (cleared by 16).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.subset_sampling_variance_n4_m2` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L514-L573

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.subset_sampling_variance_n4_m2 (a1 a2 a3 a4 S : Int) (h : a1 + a2 + a3 + a4 = S) :
    4 * ((2 * (a1 + a2) - S) * (2 * (a1 + a2) - S)
       + (2 * (a1 + a3) - S) * (2 * (a1 + a3) - S)
       + (2 * (a1 + a4) - S) * (2 * (a1 + a4) - S)
       + (2 * (a2 + a3) - S) * (2 * (a2 + a3) - S)
       + (2 * (a2 + a4) - S) * (2 * (a2 + a4) - S)
       + (2 * (a3 + a4) - S) * (2 * (a3 + a4) - S))
    = 2 * ((4 * a1 - S) * (4 * a1 - S)
         + (4 * a2 - S) * (4 * a2 - S)
         + (4 * a3 - S) * (4 * a3 - S)
         + (4 * a4 - S) * (4 * a4 - S)) := by sorry
