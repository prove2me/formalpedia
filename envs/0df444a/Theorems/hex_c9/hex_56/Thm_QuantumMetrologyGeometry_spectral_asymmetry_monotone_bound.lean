-- Prove2me | Theorems.hex_c9.hex_56.Thm_QuantumMetrologyGeometry_spectral_asymmetry_monotone_bound
-- name    : QuantumMetrologyGeometry.spectral_asymmetry_monotone_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:11.30165+00:00
-- url     : https://prove2.me/theorems/c956243e-87ce-598f-9c92-4ff7f450845a
-- title:
--   Spectral asymmetry monotone bound: ! ### Theorems 2–6: Theorem 2.1 (Spectral Incompatibility Ceiling & Odd-Parameter Holevo–SLD Parity)
-- statement:
--   ! ### Theorems 2–6: Theorem 2.1 (Spectral Incompatibility Ceiling & Odd-Parameter Holevo–SLD Parity)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMetrologyGeometry.spectral_asymmetry_monotone_bound` from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L92-L107

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.spectral_asymmetry_monotone_bound
    (pmin pmax pj pk : Int)
    (hp0 : 0 ≤ pmin)
    (h1 : pmin ≤ pj) (h2 : pj ≤ pmax)
    (h3 : pmin ≤ pk) (h4 : pk ≤ pmax) :
    intAbs (pj - pk) * (pmax + pmin) ≤ (pmax - pmin) * (pj + pk) := by sorry
