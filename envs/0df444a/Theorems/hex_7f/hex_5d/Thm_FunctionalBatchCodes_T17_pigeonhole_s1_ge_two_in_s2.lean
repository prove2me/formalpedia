-- Prove2me | Theorems.hex_7f.hex_5d.Thm_FunctionalBatchCodes_T17_pigeonhole_s1_ge_two_in_s2
-- name    : FunctionalBatchCodes.T17_pigeonhole_s1_ge_two_in_s2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:13:59.125594+00:00
-- url     : https://prove2.me/theorems/7f5d2081-1627-5564-91c6-d25a087a3482
-- title:
--   T17 pigeonhole s1 ge two in s2: T17: Exact Pigeonhole Proof that Every List of q + 2 Requests on q + 1 Lines Has s1 >= 2!
-- statement:
--   T17: Exact Pigeonhole Proof that Every List of q + 2 Requests on q + 1 Lines Has s1 >= 2!
--       Either some line has multiplicity >= 2 (giving 2 single servers on that line), OR at least 2 distinct
--       lines have multiplicity >= 1 (giving >= 2 single servers) — in ALL cases s1 >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T17_pigeonhole_s1_ge_two_in_s2` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L205-L215

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T17_pigeonhole_s1_ge_two_in_s2 (q c1 c2 : Nat)
    (hsum : c1 + c2 ≤ q + 1) (hc1_bound : c2 = 0 → c1 = q + 2) :
    2 ≤ c1 + 2 * c2 := by sorry
