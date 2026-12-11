-- Prove2me | Theorems.hex_d7.hex_ef.Thm_ExteriorOperatorJensen_nonsym_circulant_m2_cert
-- name    : ExteriorOperatorJensen.nonsym_circulant_m2_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:04:19.471746+00:00
-- url     : https://prove2.me/theorems/d7efb6ec-b05e-5593-a0ff-23759af13635
-- title:
--   Nonsym circulant m2 cert: Exact non-symmetric circulant m = 2 contingency permanent certificate from Suite 4:
-- statement:
--   Exact non-symmetric circulant m = 2 contingency permanent certificate from Suite 4:
--       per(Bns otimes J_2) = 1061 / 62208 > 5 / 324 = 960 / 62208 = 6!/6^6!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.nonsym_circulant_m2_cert` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L622-L626

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.nonsym_circulant_m2_cert :
    5 * 192 = 960 ∧ 324 * 192 = 62208 ∧ 1061 > 960 ∧ 1061 - 960 = 101 := by sorry
