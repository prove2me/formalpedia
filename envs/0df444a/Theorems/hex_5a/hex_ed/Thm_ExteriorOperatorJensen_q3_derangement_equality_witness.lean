-- Prove2me | Theorems.hex_5a.hex_ed.Thm_ExteriorOperatorJensen_q3_derangement_equality_witness
-- name    : ExteriorOperatorJensen.q3_derangement_equality_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:02:35.228976+00:00
-- url     : https://prove2.me/theorems/5aedec88-a1f6-5e60-9ac1-2e7520803299
-- title:
--   Q3 derangement equality witness: Exact equality witness at the 3x3 derangement D_3: (x, y, z) = (-2, 1, 1), M = 2
-- statement:
--   Exact equality witness at the 3x3 derangement D_3: (x, y, z) = (-2, 1, 1), M = 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.q3_derangement_equality_witness` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L374-L378

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.q3_derangement_equality_witness :
    (-2 : Int) + 1 + 1 = 0 ∧
    2 * ((-2) * (-2) + 1 * 1 + 1 * 1) + 2 * ((-2) * (-2) * (-2) + 1 * 1 * 1 + 1 * 1 * 1) = 0 := by sorry
