-- Prove2me | Theorems.hex_93.hex_8d.Thm_CovariantQECGeometry_binom_absorption
-- name    : CovariantQECGeometry.binom_absorption
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:48:07.228565+00:00
-- url     : https://prove2.me/theorems/938d62c3-36d9-5586-b5a4-a7ef2c6d16c4
-- title:
--   Binom absorption (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.binom_absorption` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L79-L91

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.binom_absorption :
    ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by sorry
