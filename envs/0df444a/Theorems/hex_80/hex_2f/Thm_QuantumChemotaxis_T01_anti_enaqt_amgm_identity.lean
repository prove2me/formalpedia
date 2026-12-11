-- Prove2me | Theorems.hex_80.hex_2f.Thm_QuantumChemotaxis_T01_anti_enaqt_amgm_identity
-- name    : QuantumChemotaxis.T01_anti_enaqt_amgm_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T06:52:08.40673+00:00
-- url     : https://prove2.me/theorems/802fb0a4-028b-5877-af9b-e3547b99ffcc
-- title:
--   T01 anti enaqt amgm identity: T01: Exact AM-GM identity governing the r=0 QFI minimum at A = |d|:
-- statement:
--   T01: Exact AM-GM identity governing the r=0 QFI minimum at A = |d|:
--       (A^2 + d^2) * (2*d + y) - 2*d * (A^2 + A*y + d^2) = y * (A - d)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChemotaxis.T01_anti_enaqt_amgm_identity` from `lean/QuantumChemotaxis.lean` (`ARR-2026-013SZCYP3H84WADN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Adva", AIRR.SCIENCE record ARR-2026-013SZCYP3H84WADN, https://airr.science/papers/ARR-2026-013SZCYP3H84WADN/ — lean/QuantumChemotaxis.lean#L28-L67

theorem QuantumChemotaxis.T01_anti_enaqt_amgm_identity (A d y : Int) :
    (A * A + d * d) * (2 * d + y) - 2 * d * (A * A + A * y + d * d) =
    y * ((A - d) * (A - d)) := by sorry
