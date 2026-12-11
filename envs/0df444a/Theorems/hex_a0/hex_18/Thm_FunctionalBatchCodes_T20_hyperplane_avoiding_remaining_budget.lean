-- Prove2me | Theorems.hex_a0.hex_18.Thm_FunctionalBatchCodes_T20_hyperplane_avoiding_remaining_budget
-- name    : FunctionalBatchCodes.T20_hyperplane_avoiding_remaining_budget
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:14:17.29156+00:00
-- url     : https://prove2.me/theorems/a0188552-67c4-5e1a-a5d9-8291e79ed7ac
-- title:
--   T20 hyperplane avoiding remaining budget: T20: Exact Sub-Hyperplane Avoidance Remaining Budget Identity for Even q >= 4 (Theorem 3!):
-- statement:
--   T20: Exact Sub-Hyperplane Avoidance Remaining Budget Identity for Even q >= 4 (Theorem 3!):
--       When a list of T_{q, s} requests avoids a hyperplane H (n_H = 0), after extracting (q-2)/2
--       two-layer families of size h + 1 each, the remaining count is ALWAYS >= 3h/2 + 2 before the last pair
--       and equals EXACTLY h after all (q - 2)/2 pairs (served constructively by Theorem 1 in O(h^2))!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T20_hyperplane_avoiding_remaining_budget` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L234-L240

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T20_hyperplane_avoiding_remaining_budget (h : Nat) (hh : 4 ≤ h) :
    2 * h + 1 ≥ h + h / 2 + 2 := by sorry
