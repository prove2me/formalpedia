-- Prove2me | Theorems.hex_72.hex_3d.Thm_QuditBH_even_matching_disjoint_mixed
-- name    : QuditBH.even_matching_disjoint_mixed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:59:00.610817+00:00
-- url     : https://prove2.me/theorems/723d03e5-0658-5ca1-b73d-5d9cbd677355
-- title:
--   Even matching disjoint mixed: Universal matching disjointness for even `K = 2r >= 2` (Case 2: an infinity edge `(u, K-1)`
-- statement:
--   Universal matching disjointness for even `K = 2r >= 2` (Case 2: an infinity edge `(u, K-1)`
--       and a finite edge `(u, v)` with `u, v < K - 1, u != v` never share a color).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.even_matching_disjoint_mixed` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L121-L133

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.even_matching_disjoint_mixed (r u v : Nat)
    (hu : u < 2 * r - 1) (hv : v < 2 * r - 1) (huv : u ≠ v) :
    evenEdgeColor (2 * r) u (2 * r - 1) ≠ evenEdgeColor (2 * r) u v := by sorry
