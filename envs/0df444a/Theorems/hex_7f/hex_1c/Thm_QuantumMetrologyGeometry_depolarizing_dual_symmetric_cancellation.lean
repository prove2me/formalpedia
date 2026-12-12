-- Prove2me | Theorems.hex_7f.hex_1c.Thm_QuantumMetrologyGeometry_depolarizing_dual_symmetric_cancellation
-- name    : QuantumMetrologyGeometry.depolarizing_dual_symmetric_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:44.908159+00:00
-- url     : https://prove2.me/theorems/7f1cb26b-4491-5739-aeb6-628929de1249
-- title:
--   Depolarizing dual symmetric cancellation (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.depolarizing_dual_symmetric_cancellation` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L366-L377

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.depolarizing_dual_symmetric_cancellation (wk0 wk1 wl0 wl1 u v : Int) :
    let m00 := u
    let m01 := v
    let m10 := v
    let m11 := -u
    wl0 * ((wk0 - 2 * (m00 * wk0 + m01 * wk1))) +
    wl1 * ((wk1 - 2 * (m10 * wk0 + m11 * wk1))) +
    wk0 * ((wl0 + 2 * (m00 * wl0 + m01 * wl1))) +
    wk1 * ((wl1 + 2 * (m10 * wl0 + m11 * wl1))) =
    2 * (wk0 * wl0 + wk1 * wl1) := by sorry
