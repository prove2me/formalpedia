-- Prove2me | Theorems.hex_8e.hex_45.Thm_FiniteFreeRootGaps_int_le_of_sq_le_sq
-- name    : FiniteFreeRootGaps.int_le_of_sq_le_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:11:12.039118+00:00
-- url     : https://prove2.me/theorems/8e45ad41-aa9e-5685-9177-58b5d55c9af5
-- title:
--   Int le of sq le sq (ARR-2026-05GATB396D94PAR7)
-- statement:
--   Formalized theorem `FiniteFreeRootGaps.int_le_of_sq_le_sq` from **Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Compression** (`ARR-2026-05GATB396D94PAR7`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L33-L44

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.int_le_of_sq_le_sq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsq : x * x ≤ y * y) : x ≤ y := by sorry
