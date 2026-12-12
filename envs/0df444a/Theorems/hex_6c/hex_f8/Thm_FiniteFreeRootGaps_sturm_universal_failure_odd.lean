-- Prove2me | Theorems.hex_6c.hex_f8.Thm_FiniteFreeRootGaps_sturm_universal_failure_odd
-- name    : FiniteFreeRootGaps.sturm_universal_failure_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:12:41.525017+00:00
-- url     : https://prove2.me/theorems/6cf815b4-91ce-55f2-842c-ea2937fa3310
-- title:
--   Sturm universal failure odd (ARR-2026-05GATB396D94PAR7)
-- statement:
--   Formalized theorem `FiniteFreeRootGaps.sturm_universal_failure_odd` from **Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Compression** (`ARR-2026-05GATB396D94PAR7`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L590-L616

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.sturm_universal_failure_odd (d : Nat) (hd : 5 ≤ d) :
    80000 * d * (2 * d + 1) < 98596 * 2 * (d * d - 1) := by sorry
