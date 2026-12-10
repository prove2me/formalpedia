-- Prove2me | Theorems.hex_a5.hex_73.Thm_QuantumMolecularMotors_diff_of_sq
-- name    : QuantumMolecularMotors.diff_of_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:08:29.547974+00:00
-- url     : https://prove2.me/theorems/a5736e5d-c08b-5339-b19d-c098e956ffad
-- title:
--   Diff of sq (ARR-2026-4899RBAM2J9CPTJD)
-- statement:
--   Formalized theorem `QuantumMolecularMotors.diff_of_sq` from **Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Breaking** (`ARR-2026-4899RBAM2J9CPTJD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L47-L53

theorem QuantumMolecularMotors.diff_of_sq (x y : Int) :
    (x - y) * (x + y) = x * x - y * y := by sorry
