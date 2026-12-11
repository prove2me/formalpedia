-- Prove2me | Theorems.hex_ad.hex_bb.Thm_FunctionalBatchCodes_T18_concrete_even_q_parameters
-- name    : FunctionalBatchCodes.T18_concrete_even_q_parameters
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:14:05.153953+00:00
-- url     : https://prove2.me/theorems/adbb4012-51ee-54ab-ae01-a4f799235c4d
-- title:
--   T18 concrete even q parameters: T18: Exact Concrete Parameter Certifications for PG(1, 4), PG(2, 4), PG(2, 8), PG(3, 4)!
-- statement:
--   T18: Exact Concrete Parameter Certifications for PG(1, 4), PG(2, 4), PG(2, 8), PG(3, 4)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T18_concrete_even_q_parameters` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L217-L223

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T18_concrete_even_q_parameters :
    projCount 4 2 = 5 ∧ 2 * projCount 4 2 = 10 ∧
    projCount 4 3 = 21 ∧ 2 * projCount 4 3 = 42 ∧
    projCount 8 3 = 73 ∧ 2 * projCount 8 3 = 146 ∧
    projCount 4 4 = 85 ∧ 2 * projCount 4 4 = 170 := by sorry
