-- Prove2me | Theorems.hex_c9.hex_cf.Thm_FiniteFreeRootGaps_int_mul_le_mul_of_nonneg
-- name    : FiniteFreeRootGaps.int_mul_le_mul_of_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:11:03.226937+00:00
-- url     : https://prove2.me/theorems/c9cfa7f5-0b33-538e-a449-07f76f42658a
-- title:
--   Int mul le mul of nonneg (ARR-2026-05GATB396D94PAR7)
-- statement:
--   Formalized theorem `FiniteFreeRootGaps.int_mul_le_mul_of_nonneg` from **Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Compression** (`ARR-2026-05GATB396D94PAR7`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L26-L31

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.int_mul_le_mul_of_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by sorry
