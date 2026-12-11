-- Prove2me | Theorems.hex_79.hex_da.Thm_ExteriorOperatorJensen_hessian_exceeds_schur_ostrowski
-- name    : ExteriorOperatorJensen.hessian_exceeds_schur_ostrowski
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:05:01.676679+00:00
-- url     : https://prove2.me/theorems/79da84ed-a1b8-53cf-9666-f53cdb830424
-- title:
--   Hessian exceeds schur ostrowski: Exact Hessian constant comparison: d / (2r(d-r)) > (d-1) / (2r(d-r)) for all d >= 2, 1 <= r <= d-1
-- statement:
--   Exact Hessian constant comparison: d / (2r(d-r)) > (d-1) / (2r(d-r)) for all d >= 2, 1 <= r <= d-1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.hessian_exceeds_schur_ostrowski` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L665-L670

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.hessian_exceeds_schur_ostrowski (d r : Int) (_hd : 2 ≤ d) (hr1 : 1 ≤ r) (hr2 : r ≤ d - 1) :
    (d - 1) < d ∧ 0 < 2 * r * (d - r) := by sorry
