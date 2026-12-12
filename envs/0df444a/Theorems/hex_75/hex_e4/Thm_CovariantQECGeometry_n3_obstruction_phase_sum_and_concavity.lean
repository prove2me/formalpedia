-- Prove2me | Theorems.hex_75.hex_e4.Thm_CovariantQECGeometry_n3_obstruction_phase_sum_and_concavity
-- name    : CovariantQECGeometry.n3_obstruction_phase_sum_and_concavity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:48:57.68124+00:00
-- url     : https://prove2.me/theorems/75e400dd-5676-5003-89c9-3dfb6de5bb6e
-- title:
--   N3 obstruction phase sum and concavity: 8. n = 3 Catalan obstruction phase-sum identity and homogeneous concavity certificate:
-- statement:
--   8. n = 3 Catalan obstruction phase-sum identity and homogeneous concavity certificate:
--       theta_1 + theta_2 + theta_3 = 0 for all phase angles, and for c/d = cos(psi/4) in [1/sqrt(2), 1]
--       the homogeneous numerator 2*c^2 - d^2 + c*d of -g''(psi) is strictly positive (plus 27 < 32).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.n3_obstruction_phase_sum_and_concavity` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L259-L268

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.n3_obstruction_phase_sum_and_concavity
    (a1 a2 a3 b1 b2 b3 c d : Int) (hc : 0 < c) (hd : 0 < d) (hcos : d ^ 2 ≤ 2 * c ^ 2) :
    ((a2 - b3) - (a3 - b2)) + ((a3 - b1) - (a1 - b3)) + ((a1 - b2) - (a2 - b1)) = 0
    ∧ 0 < 2 * c ^ 2 - d ^ 2 + c * d
    ∧ 27 < 32 := by sorry
