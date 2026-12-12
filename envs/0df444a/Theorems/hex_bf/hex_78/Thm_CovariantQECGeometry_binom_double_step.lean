-- Prove2me | Theorems.hex_bf.hex_78.Thm_CovariantQECGeometry_binom_double_step
-- name    : CovariantQECGeometry.binom_double_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:48:13.159878+00:00
-- url     : https://prove2.me/theorems/bf78b4a4-2e05-5dc7-8628-87579bf01a5c
-- title:
--   Binom double step (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.binom_double_step` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L93-L103

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.binom_double_step :
    ∀ k : Nat, 1 ≤ k → 2 * binom (2 * k) k ≤ binom (2 * (k + 1)) (k + 1) := by sorry
