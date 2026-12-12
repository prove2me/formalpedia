-- Prove2me | Theorems.hex_64.hex_a7.Thm_ShiftedSemigroupCore_listSum_pos
-- name    : ShiftedSemigroupCore.listSum_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:09:21.010214+00:00
-- url     : https://prove2.me/theorems/64a7661e-0d51-573a-b152-a25076f66716
-- title:
--   List Sum pos: Helper: a non-empty list of elements `≥ 1` has `listSum ≥ 1`
-- statement:
--   Helper: a non-empty list of elements `≥ 1` has `listSum ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.listSum_pos` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L305-L313

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.listSum_pos {xs : List Nat} (hne : xs ≠ [])
    (hpos : ∀ b ∈ xs, 1 ≤ b) : 1 ≤ listSum xs := by sorry
