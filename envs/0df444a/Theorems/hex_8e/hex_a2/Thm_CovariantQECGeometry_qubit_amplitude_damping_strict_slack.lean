-- Prove2me | Theorems.hex_8e.hex_a2.Thm_CovariantQECGeometry_qubit_amplitude_damping_strict_slack
-- name    : CovariantQECGeometry.qubit_amplitude_damping_strict_slack
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:49:41.169737+00:00
-- url     : https://prove2.me/theorems/8ea203be-2768-56a6-a4c7-774eee9f20fc
-- title:
--   Qubit amplitude damping strict slack: 13. Single-qubit amplitude damping (gamma = 1 - s^2, s = a/b in (0, 1)):
-- statement:
--   13. Single-qubit amplitude damping (gamma = 1 - s^2, s = a/b in (0, 1)):
--       exact optimal infidelity factorization 4*b^2 - (b+a)^2 = (b-a)*(3*b+a) and strictly positive
--       Cauchy-Schwarz slack (q_{1,0} - q_{0,1})^2 = (4*a^2*(b-a)^2)/(16*b^4) > 0 for all gamma in (0, 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.qubit_amplitude_damping_strict_slack` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L314-L324

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.qubit_amplitude_damping_strict_slack (a b : Int) (ha : 0 < a) (hab : a < b) :
    4 * b ^ 2 - (b + a) ^ 2 = (b - a) * (3 * b + a)
    ∧ ((b ^ 2 - a ^ 2) - (b - a) ^ 2) ^ 2 = 4 * a ^ 2 * (b - a) ^ 2
    ∧ 0 < 4 * a ^ 2 * (b - a) ^ 2 := by sorry
