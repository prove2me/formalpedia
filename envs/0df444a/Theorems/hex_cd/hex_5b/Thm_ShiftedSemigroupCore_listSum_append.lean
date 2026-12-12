-- Prove2me | Theorems.hex_cd.hex_5b.Thm_ShiftedSemigroupCore_listSum_append
-- name    : ShiftedSemigroupCore.listSum_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:08:19.935425+00:00
-- url     : https://prove2.me/theorems/cd5b25ab-422a-5ddb-8f57-96d1f6386eca
-- title:
--   List Sum append (ARR-2026-5G15HR2KWY9RP8T2)
-- statement:
--   Formalized theorem `ShiftedSemigroupCore.listSum_append` from **Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups** (`ARR-2026-5G15HR2KWY9RP8T2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L240-L244

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by sorry
