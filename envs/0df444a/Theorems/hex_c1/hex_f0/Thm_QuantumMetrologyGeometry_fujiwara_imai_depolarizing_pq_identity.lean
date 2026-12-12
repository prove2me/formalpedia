-- Prove2me | Theorems.hex_c1.hex_f0.Thm_QuantumMetrologyGeometry_fujiwara_imai_depolarizing_pq_identity
-- name    : QuantumMetrologyGeometry.fujiwara_imai_depolarizing_pq_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:16.319369+00:00
-- url     : https://prove2.me/theorems/c1f0c20f-f527-59d0-ad0a-3a799ccbd94d
-- title:
--   Fujiwara imai depolarizing pq identity (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.fujiwara_imai_depolarizing_pq_identity` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L292-L294

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.fujiwara_imai_depolarizing_pq_identity (s : Int) :
    (1 + s) * (1 + s) - (1 + 3 * s) * (1 - s) = 4 * s * s := by sorry
