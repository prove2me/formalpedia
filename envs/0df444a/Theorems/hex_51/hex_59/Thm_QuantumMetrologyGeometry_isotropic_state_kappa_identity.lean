-- Prove2me | Theorems.hex_51.hex_59.Thm_QuantumMetrologyGeometry_isotropic_state_kappa_identity
-- name    : QuantumMetrologyGeometry.isotropic_state_kappa_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:23.290384+00:00
-- url     : https://prove2.me/theorems/51590686-73b0-5603-adc8-50c8e324b108
-- title:
--   Isotropic state kappa identity (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.isotropic_state_kappa_identity` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L151-L156

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.isotropic_state_kappa_identity (d a b : Int) :
    let pmax := a * (d - 1) + b
    let pmin := b - a
    (pmax - pmin) * ((d - 2) * a + 2 * b) = (d * a) * (pmax + pmin) := by sorry
