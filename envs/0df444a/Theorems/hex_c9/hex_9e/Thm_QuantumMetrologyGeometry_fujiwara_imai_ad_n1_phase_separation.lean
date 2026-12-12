-- Prove2me | Theorems.hex_c9.hex_9e.Thm_QuantumMetrologyGeometry_fujiwara_imai_ad_n1_phase_separation
-- name    : QuantumMetrologyGeometry.fujiwara_imai_ad_n1_phase_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:22.50562+00:00
-- url     : https://prove2.me/theorems/c99e6884-e785-5678-a130-5c37df3f75e2
-- title:
--   Fujiwara imai ad n1 phase separation (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.fujiwara_imai_ad_n1_phase_separation` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L296-L301

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.fujiwara_imai_ad_n1_phase_separation (t b : Int) (ht : 0 < t) (htb : t < b) :
    (b + t) * (b + t) - (4 * b * b - 3 * (b * b - t * t)) = 2 * t * (b - t) ∧
    0 < 2 * t * (b - t) := by sorry
