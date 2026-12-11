-- Prove2me | Theorems.hex_8f.hex_71.Thm_ExteriorOperatorJensen_unit_spectral_gap_cert_d4_r2
-- name    : ExteriorOperatorJensen.unit_spectral_gap_cert_d4_r2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:01:50.20258+00:00
-- url     : https://prove2.me/theorems/8f7159d3-3c26-5734-9674-921cc7586932
-- title:
--   Unit spectral gap cert d4 r2: Exact rational unit spectral-gap certificate at d = 4, r = 2, w = (1, 10, 10, 10):
-- statement:
--   Exact rational unit spectral-gap certificate at d = 4, r = 2, w = (1, 10, 10, 10):
--       (y^T D^{-1} y) / (v^T Cov v) = 47 / 42 > 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.unit_spectral_gap_cert_d4_r2` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L197-L201

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.unit_spectral_gap_cert_d4_r2 :
    160 * 42 + 160 * 5 = 47 * 160 ∧ 47 > 42 := by sorry
