-- Prove2me | Theorems.hex_9e.hex_b0.Thm_QuantumMolecularMotors_T23_book_series_coeff_pos
-- name    : QuantumMolecularMotors.T23_book_series_coeff_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:10:09.703328+00:00
-- url     : https://prove2.me/theorems/9eb0d783-31ff-5a81-af91-bf489b4d2feb
-- title:
--   T23 book series coeff pos: T23: Book power-series coefficient positivity for (artanh(r)/r)*(1 - r^2/3) > 1 (k >= 2)
-- statement:
--   T23: Book power-series coefficient positivity for (artanh(r)/r)*(1 - r^2/3) > 1 (k >= 2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T23_book_series_coeff_pos` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L270-L272

theorem QuantumMolecularMotors.T23_book_series_coeff_pos (k : Int) (hk : 2 ≤ k) :
    3 * (2 * k - 1) - (2 * k + 1) = 4 * (k - 1) ∧ 0 < 4 * (k - 1) := by sorry
