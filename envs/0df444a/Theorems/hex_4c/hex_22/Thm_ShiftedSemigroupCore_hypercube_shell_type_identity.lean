-- Prove2me | Theorems.hex_4c.hex_22.Thm_ShiftedSemigroupCore_hypercube_shell_type_identity
-- name    : ShiftedSemigroupCore.hypercube_shell_type_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:56:17.682878+00:00
-- url     : https://prove2.me/theorems/4c22a9cc-f4a8-570c-9e3a-94685de5b69b
-- title:
--   Hypercube shell type identity: **Theorem 4.1(b)–(c) (Exact Discrete Cube-Shell Volume Identity):**
-- statement:
--   **Theorem 4.1(b)–(c) (Exact Discrete Cube-Shell Volume Identity):**
--       Adding the lower peak count $|\operatorname{Peak}(A_{m, d})| = (d - 2) c + 1 - (d - 1)^m$
--       to the saturated upper band $c$ yields the exact cube-shell volume $d^m - (d - 1)^m$.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.hypercube_shell_type_identity` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L649-L663

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.hypercube_shell_type_identity (m d : Nat) (hd : 2 ≤ d) :
    let c := geomSpan d m
    ((d - 2) * c + 1 - (d - 1) ^ m) + c = d ^ m - (d - 1) ^ m := by sorry
