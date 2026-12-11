-- Prove2me | Theorems.hex_c0.hex_4c.Thm_QuantumChemotaxis_T03_anti_enaqt_deriv_sign
-- name    : QuantumChemotaxis.T03_anti_enaqt_deriv_sign
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T06:52:14.324097+00:00
-- url     : https://prove2.me/theorems/c04ce865-d30f-5ce6-a3ca-00c689e09c24
-- title:
--   T03 anti enaqt deriv sign: T03: Exact sign of dQ/dA|_{r=0}: numerator is y*(A^2 - d^2) = y*(A - d)*(A + d)
-- statement:
--   T03: Exact sign of dQ/dA|_{r=0}: numerator is y*(A^2 - d^2) = y*(A - d)*(A + d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChemotaxis.T03_anti_enaqt_deriv_sign` from `lean/QuantumChemotaxis.lean` (`ARR-2026-013SZCYP3H84WADN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Adva", AIRR.SCIENCE record ARR-2026-013SZCYP3H84WADN, https://airr.science/papers/ARR-2026-013SZCYP3H84WADN/ — lean/QuantumChemotaxis.lean#L76-L83

theorem QuantumChemotaxis.T03_anti_enaqt_deriv_sign (A d y : Int) :
    y * (A * A - d * d) = y * ((A - d) * (A + d)) := by sorry
