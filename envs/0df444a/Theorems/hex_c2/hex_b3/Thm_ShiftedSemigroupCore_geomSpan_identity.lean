-- Prove2me | Theorems.hex_c2.hex_b3.Thm_ShiftedSemigroupCore_geomSpan_identity
-- name    : ShiftedSemigroupCore.geomSpan_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:49:58.653952+00:00
-- url     : https://prove2.me/theorems/c2b3c6b1-4f3e-5600-b44f-5bd8e2ac7c29
-- title:
--   Geom Span identity: Exact geometric-sum identity `(d - 1) * geomSpan d m + 1 = d ^ m`
-- statement:
--   Exact geometric-sum identity `(d - 1) * geomSpan d m + 1 = d ^ m`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.geomSpan_identity` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L512-L526

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.geomSpan_identity (d : Nat) (hd : 1 ≤ d) : ∀ m : Nat,
    (d - 1) * geomSpan d m + 1 = d ^ m := by sorry
