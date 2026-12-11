-- Prove2me | Theorems.hex_8e.hex_43.Thm_FunctionalBatchCodes_T04_projective_simplex_capacity_upper_bound
-- name    : FunctionalBatchCodes.T04_projective_simplex_capacity_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:14:22.841509+00:00
-- url     : https://prove2.me/theorems/8e43d70b-e230-50fc-90e1-09bda31dab82
-- title:
--   T04 projective simplex capacity upper bound: T04: Single Projective-Simplex Code P_{q, s} (Length N, 1 Server per Line) Sharp Upper Bound:
-- statement:
--   T04: Single Projective-Simplex Code P_{q, s} (Length N, 1 Server per Line) Sharp Upper Bound:
--       At n = N, nL = 1, 2 * t <= N + 1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T04_projective_simplex_capacity_upper_bound` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L39-L44

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T04_projective_simplex_capacity_upper_bound (N t s1 s2 : Nat) (hN : 1 ≤ N)
    (ht : t = s1 + s2) (hs1 : s1 ≤ 1) (hs2 : 2 * s2 ≤ N - 1) :
    2 * t ≤ N + 1 := by sorry
