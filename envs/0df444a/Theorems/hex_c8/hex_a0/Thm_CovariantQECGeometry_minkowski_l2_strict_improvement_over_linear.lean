-- Prove2me | Theorems.hex_c8.hex_a0.Thm_CovariantQECGeometry_minkowski_l2_strict_improvement_over_linear
-- name    : CovariantQECGeometry.minkowski_l2_strict_improvement_over_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:04.964322+00:00
-- url     : https://prove2.me/theorems/c8a0ca7e-64c3-52d9-8e56-dc58308a6d98
-- title:
--   Minkowski l2 strict improvement over linear: 20. Exact strict improvement of the Minkowski L^2 bound (K*s - (K-1))^2 over the linear
-- statement:
--   20. Exact strict improvement of the Minkowski L^2 bound (K*s - (K-1))^2 over the linear
--       bound 1 - K^2*(1 - s^2) for every K >= 2 and every s = a/b in (0, 1):
--       exact closed-form gap 2*K*(K-1)*b*(b-a) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.minkowski_l2_strict_improvement_over_linear` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L416-L428

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.minkowski_l2_strict_improvement_over_linear (K a b : Int) (hK : 2 ≤ K) (hab : a < b) (hb : 0 < b) :
    (K * a - (K - 1) * b) ^ 2 - (b ^ 2 - K ^ 2 * (b ^ 2 - a ^ 2))
      = 2 * K * (K - 1) * b * (b - a)
    ∧ 0 < 2 * K * (K - 1) * b * (b - a) := by sorry
