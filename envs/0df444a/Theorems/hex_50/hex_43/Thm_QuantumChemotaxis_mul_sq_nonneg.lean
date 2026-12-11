-- Prove2me | Theorems.hex_50.hex_43.Thm_QuantumChemotaxis_mul_sq_nonneg
-- name    : QuantumChemotaxis.mul_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T06:56:46.559398+00:00
-- url     : https://prove2.me/theorems/5043f248-0065-53db-ab0d-8cbdcbd4f971
-- title:
--   Mul sq nonneg (ARR-2026-013SZCYP3H84WADN)
-- statement:
--   Formalized theorem `QuantumChemotaxis.mul_sq_nonneg` from **Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Advantage** (`ARR-2026-013SZCYP3H84WADN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumChemotaxis.lean` (`ARR-2026-013SZCYP3H84WADN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Adva", AIRR.SCIENCE record ARR-2026-013SZCYP3H84WADN, https://airr.science/papers/ARR-2026-013SZCYP3H84WADN/ — lean/QuantumChemotaxis.lean#L21-L22

theorem QuantumChemotaxis.mul_sq_nonneg (a x : Int) (ha : 0 ≤ a) : 0 ≤ a * (x * x) := by sorry
