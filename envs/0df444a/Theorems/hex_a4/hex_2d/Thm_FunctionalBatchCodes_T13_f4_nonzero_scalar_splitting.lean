-- Prove2me | Theorems.hex_a4.hex_2d.Thm_FunctionalBatchCodes_T13_f4_nonzero_scalar_splitting
-- name    : FunctionalBatchCodes.T13_f4_nonzero_scalar_splitting
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:13:29.592758+00:00
-- url     : https://prove2.me/theorems/a42d0593-22ba-5663-b2f8-3a60414c9d86
-- title:
--   T13 f4 nonzero scalar splitting: T13: Exact F_4 Nonzero Scalar-Splitting Identity (Theorem 2 Part b):
-- statement:
--   T13: Exact F_4 Nonzero Scalar-Splitting Identity (Theorem 2 Part b):
--       Every element of F_4 is a sum of two nonzero elements of F_4 (e.g. 1 = w + w^2, 0 = 1 + 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T13_f4_nonzero_scalar_splitting` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L172-L176

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T13_f4_nonzero_scalar_splitting :
    ∀ target : Fin 4, ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ f4Add a b = target := by sorry
