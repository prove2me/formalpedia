-- Prove2me | Theorems.hex_68.hex_fd.Thm_QuantumMetrologyGeometry_qubit_purity_kappa_identity
-- name    : QuantumMetrologyGeometry.qubit_purity_kappa_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:17.157483+00:00
-- url     : https://prove2.me/theorems/68fd0b3e-c940-5fde-a01c-6be0b7c76915
-- title:
--   Qubit purity kappa identity (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.qubit_purity_kappa_identity` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L146-L149

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.qubit_purity_kappa_identity (pmax pmin : Int) :
    2 * (pmax * pmax + pmin * pmin) - (pmax + pmin) * (pmax + pmin) =
    (pmax - pmin) * (pmax - pmin) := by sorry
