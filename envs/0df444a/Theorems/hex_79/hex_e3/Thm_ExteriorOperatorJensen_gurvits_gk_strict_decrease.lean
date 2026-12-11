-- Prove2me | Theorems.hex_79.hex_e3.Thm_ExteriorOperatorJensen_gurvits_gk_strict_decrease
-- name    : ExteriorOperatorJensen.gurvits_gk_strict_decrease
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:04:25.043729+00:00
-- url     : https://prove2.me/theorems/79e377a3-0473-57ac-a733-ad258a4aa52d
-- title:
--   Gurvits gk strict decrease: Exact Gurvits single-step factor monotonicity g(k) = ((k-1)/k)^{k-1}:
-- statement:
--   Exact Gurvits single-step factor monotonicity g(k) = ((k-1)/k)^{k-1}:
--       g(2) = 1/2 > g(3) = 4/9 > g(4) = 27/64 > g(5) = 256/625.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.gurvits_gk_strict_decrease` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L628-L632

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.gurvits_gk_strict_decrease :
    1 * 9 > 4 * 2 ∧ 4 * 64 > 27 * 9 ∧ 27 * 625 > 256 * 64 := by sorry
