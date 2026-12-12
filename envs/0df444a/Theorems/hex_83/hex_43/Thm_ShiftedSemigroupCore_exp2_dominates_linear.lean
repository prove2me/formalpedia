-- Prove2me | Theorems.hex_83.hex_43.Thm_ShiftedSemigroupCore_exp2_dominates_linear
-- name    : ShiftedSemigroupCore.exp2_dominates_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:51:34.270368+00:00
-- url     : https://prove2.me/theorems/83436bef-e3fc-5378-85ae-56d88103e184
-- title:
--   Exp2 dominates linear: Helper: `2 * (m + 2) + 1 ≤ 2 ^ m` and `m + 1 ≤ 2 ^ (m - 1)` for all `m ≥ 4`
-- statement:
--   Helper: `2 * (m + 2) + 1 ≤ 2 ^ m` and `m + 1 ≤ 2 ^ (m - 1)` for all `m ≥ 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.exp2_dominates_linear` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L791-L811

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.exp2_dominates_linear : ∀ m : Nat, 4 ≤ m →
    2 * (m + 2) + 1 ≤ 2 ^ m ∧ m + 1 ≤ 2 ^ (m - 1) := by sorry
