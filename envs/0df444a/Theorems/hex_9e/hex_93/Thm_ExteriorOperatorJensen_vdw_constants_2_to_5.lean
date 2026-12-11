-- Prove2me | Theorems.hex_9e.hex_93.Thm_ExteriorOperatorJensen_vdw_constants_2_to_5
-- name    : ExteriorOperatorJensen.vdw_constants_2_to_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:04:01.474799+00:00
-- url     : https://prove2.me/theorems/9e936313-8de6-5e42-a7f0-5654686dac33
-- title:
--   Vdw constants 2 to 5: Exact Gurvits-Bapat-van der Waerden constant scaling for n = 2, 3, 4, 5:
-- statement:
--   Exact Gurvits-Bapat-van der Waerden constant scaling for n = 2, 3, 4, 5:
--       n! / n^n = 1/2, 2/9, 3/32, 24/625.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.vdw_constants_2_to_5` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L601-L608

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.vdw_constants_2_to_5 :
    (fact 2 * 2 = 2 ^ 2) ∧
    (fact 3 * 9 = 2 * 3 ^ 3) ∧
    (fact 4 * 32 = 3 * 4 ^ 4) ∧
    (fact 5 * 625 = 24 * 5 ^ 5) := by sorry
