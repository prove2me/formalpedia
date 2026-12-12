-- Prove2me | Theorems.hex_9f.hex_9a.Thm_CovariantQECGeometry_minkowski_l2_list_squared
-- name    : CovariantQECGeometry.minkowski_l2_list_squared
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:51:33.133212+00:00
-- url     : https://prove2.me/theorems/9f9a9e6e-8f2a-5644-87e2-f197d25ff091
-- title:
--   Minkowski l2 list squared: 19. Universal arbitrary-Kraus-rank squared Minkowski L^2 triangle inequality over Int lists:
-- statement:
--   19. Universal arbitrary-Kraus-rank squared Minkowski L^2 triangle inequality over Int lists:
--       (sum(a+b)^2 - sum a^2 - sum b^2)^2 <= 4 * (sum a^2) * (sum b^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.minkowski_l2_list_squared` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L406-L414

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.minkowski_l2_list_squared (xs : List (Int × Int)) :
    (sumSqAdd xs - sumSqFst xs - sumSqSnd xs) ^ 2 ≤ 4 * sumSqFst xs * sumSqSnd xs := by sorry
