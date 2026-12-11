-- Prove2me | Theorems.hex_d4.hex_28.Thm_ExteriorOperatorJensen_two_mul_le_sq_add_sq
-- name    : ExteriorOperatorJensen.two_mul_le_sq_add_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:05:07.301824+00:00
-- url     : https://prove2.me/theorems/d42861da-69f2-5d6d-aa2a-b10f625e4cef
-- title:
--   Two mul le sq add sq (ARR-2026-1PNT6T3FZ49QC8WS)
-- statement:
--   Formalized theorem `ExteriorOperatorJensen.two_mul_le_sq_add_sq` from **Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits Mixed Discriminant Inequalities** (`ARR-2026-1PNT6T3FZ49QC8WS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L27-L33

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by sorry
