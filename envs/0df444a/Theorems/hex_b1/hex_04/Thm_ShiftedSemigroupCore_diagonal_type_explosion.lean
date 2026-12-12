-- Prove2me | Theorems.hex_b1.hex_04.Thm_ShiftedSemigroupCore_diagonal_type_explosion
-- name    : ShiftedSemigroupCore.diagonal_type_explosion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:54:28.359917+00:00
-- url     : https://prove2.me/theorems/b104daac-dc91-579b-a5b0-de90160b3cd1
-- title:
--   Diagonal type explosion: **Theorem 4.1(d) (Unbounded Diagonal Type-to-Span Explosion):**
-- statement:
--   **Theorem 4.1(d) (Unbounded Diagonal Type-to-Span Explosion):**
--       For every $d \ge 2$, $2 (d - 1)^d < d^d$ and $(d - 1) \cdot c(d, d) < 2(d^d - (d - 1)^d)$,
--       proving $t(M_n(A_{d, d})) / c > (d - 1) / 2 \to \infty$ with zero calculus.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.diagonal_type_explosion` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L730-L751

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.diagonal_type_explosion (d : Nat) (hd : 2 ≤ d) :
    2 * (d - 1) ^ d < d ^ d ∧
    (d - 1) * geomSpan d d < 2 * (d ^ d - (d - 1) ^ d) := by sorry
