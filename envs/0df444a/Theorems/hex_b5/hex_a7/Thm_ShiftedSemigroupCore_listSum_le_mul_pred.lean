-- Prove2me | Theorems.hex_b5.hex_a7.Thm_ShiftedSemigroupCore_listSum_le_mul_pred
-- name    : ShiftedSemigroupCore.listSum_le_mul_pred
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:09:01.317601+00:00
-- url     : https://prove2.me/theorems/b5a73ee1-b1fa-5a42-921f-59af689cb306
-- title:
--   List Sum le mul pred: Helper: list sum of a bounded list is at most `len * (c - 1)`
-- statement:
--   Helper: list sum of a bounded list is at most `len * (c - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.listSum_le_mul_pred` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L292-L303

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.listSum_le_mul_pred {c : Nat} (xs : List Nat)
    (hb : ∀ b ∈ xs, b ≤ c - 1) : listSum xs ≤ xs.length * (c - 1) := by sorry
