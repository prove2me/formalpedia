-- Prove2me | Theorems.hex_69.hex_ad.Thm_CovariantQECGeometry_sumSqFst_nonneg
-- name    : CovariantQECGeometry.sumSqFst_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:45.652314+00:00
-- url     : https://prove2.me/theorems/69ad7bec-0cc8-5579-9d08-f36a2a4d51ff
-- title:
--   Sum Sq Fst nonneg (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.sumSqFst_nonneg` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L55-L61

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.sumSqFst_nonneg : ∀ xs : List (Int × Int), 0 ≤ sumSqFst xs := by sorry
