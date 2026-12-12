-- Prove2me | Theorems.hex_66.hex_0f.Thm_CovariantQECGeometry_eastin_knill_strict_improvement_over_linear
-- name    : CovariantQECGeometry.eastin_knill_strict_improvement_over_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:48:36.977281+00:00
-- url     : https://prove2.me/theorems/660f5aa4-55f5-5a12-99b3-4aff2a79e5c9
-- title:
--   Eastin knill strict improvement over linear: 4. Strict non-asymptotic improvement over the linear Eastin-Knill bound:
-- statement:
--   4. Strict non-asymptotic improvement over the linear Eastin-Knill bound:
--       for all 0 < a <= b (eta = a/b in (0, 1]), 2*b^2 - a^2 > 0 and
--       (2*b^2 - a^2)^2 - 4*b^2*(b^2 - a^2) = a^4 > 0, certifying eps_EA > eta/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.eastin_knill_strict_improvement_over_linear` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L205-L219

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.eastin_knill_strict_improvement_over_linear (a b : Int) (ha : 0 < a) (hab : a ≤ b) :
    0 < 2 * b ^ 2 - a ^ 2
    ∧ (2 * b ^ 2 - a ^ 2) ^ 2 - 4 * b ^ 2 * (b ^ 2 - a ^ 2) = a ^ 4
    ∧ 0 < a ^ 4 := by sorry
