-- Prove2me | Theorems.hex_d8.hex_c0.Thm_ShiftedSemigroupCore_peak_count_nonneg_aux
-- name    : ShiftedSemigroupCore.peak_count_nonneg_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:53:07.642128+00:00
-- url     : https://prove2.me/theorems/d8c0e77f-842b-5829-b3ec-9883391d4f11
-- title:
--   Peak count nonneg aux: Helper: `(d - 1)^m ≤ (d - 2) * geomSpan d m + 1` for all `d ≥ 2` and `m`
-- statement:
--   Helper: `(d - 1)^m ≤ (d - 2) * geomSpan d m + 1` for all `d ≥ 2` and `m`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.peak_count_nonneg_aux` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L597-L615

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.peak_count_nonneg_aux (d : Nat) (hd : 2 ≤ d) : ∀ m : Nat,
    (d - 1) ^ m ≤ (d - 2) * geomSpan d m + 1 := by sorry
