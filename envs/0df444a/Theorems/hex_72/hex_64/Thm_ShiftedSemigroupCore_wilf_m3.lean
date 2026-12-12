-- Prove2me | Theorems.hex_72.hex_64.Thm_ShiftedSemigroupCore_wilf_m3
-- name    : ShiftedSemigroupCore.wilf_m3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:55:35.019326+00:00
-- url     : https://prove2.me/theorems/72640bbe-dff2-5dbc-9acd-9c13534c3cc9
-- title:
--   Wilf m3: Helper: exact `m = 3` Wilf inequality for all `d ≥ 3`
-- statement:
--   Helper: exact `m = 3` Wilf inequality for all `d ≥ 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.wilf_m3` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L877-L891

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.wilf_m3 (d : Nat) (hd : 3 ≤ d) :
    4 * d ^ 5 ≤ 8 * (4 * (d - 1) * d ^ 3 + (d - 1) ^ 5) := by sorry
