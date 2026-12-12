-- Prove2me | Theorems.hex_78.hex_6a.Thm_QuantumMetrologyGeometry_depolarizing_primal_cauchy_schwarz_opt
-- name    : QuantumMetrologyGeometry.depolarizing_primal_cauchy_schwarz_opt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:24:32.225854+00:00
-- url     : https://prove2.me/theorems/786ab05f-8a20-5121-b160-5716470e811f
-- title:
--   Depolarizing primal cauchy schwarz opt (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.depolarizing_primal_cauchy_schwarz_opt` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L359-L364

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.depolarizing_primal_cauchy_schwarz_opt (x y u v : Int) :
    (x * x * u + y * y * v) * (u + v) - (x + y) * (x + y) * u * v =
    (x * u - y * v) * (x * u - y * v) ∧
    (x + y) * (x + y) * u * v ≤ (x * x * u + y * y * v) * (u + v) := by sorry
