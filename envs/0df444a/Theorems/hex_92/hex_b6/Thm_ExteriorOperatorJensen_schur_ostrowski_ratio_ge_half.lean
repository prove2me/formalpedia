-- Prove2me | Theorems.hex_92.hex_b6.Thm_ExteriorOperatorJensen_schur_ostrowski_ratio_ge_half
-- name    : ExteriorOperatorJensen.schur_ostrowski_ratio_ge_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:04:31.10203+00:00
-- url     : https://prove2.me/theorems/92b6f395-601c-515b-a2c4-6bf388264e9a
-- title:
--   Schur ostrowski ratio ge half: Exact asymptotic Schur-Ostrowski ratio (d-1)/d approaches 1 and exceeds 1/2 for all d >= 2
-- statement:
--   Exact asymptotic Schur-Ostrowski ratio (d-1)/d approaches 1 and exceeds 1/2 for all d >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.schur_ostrowski_ratio_ge_half` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L634-L637

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.schur_ostrowski_ratio_ge_half (d : Int) (hd : 2 ≤ d) :
    d ≤ 2 * (d - 1) := by sorry
