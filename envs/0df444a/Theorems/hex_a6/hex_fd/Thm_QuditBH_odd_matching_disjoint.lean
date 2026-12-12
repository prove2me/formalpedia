-- Prove2me | Theorems.hex_a6.hex_fd.Thm_QuditBH_odd_matching_disjoint
-- name    : QuditBH.odd_matching_disjoint
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:58:48.819469+00:00
-- url     : https://prove2.me/theorems/a6fdba94-b706-56db-b297-106d7a9f81e9
-- title:
--   Odd matching disjoint: Universal matching disjointness for odd `K`: if two edges incident to the same vertex `u`
-- statement:
--   Universal matching disjointness for odd `K`: if two edges incident to the same vertex `u`
--       receive the same color `(u + v1) % K = (u + v2) % K` with `v1, v2 < K`, then `v1 = v2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.odd_matching_disjoint` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L69-L74

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.odd_matching_disjoint (K u v1 v2 : Nat)
    (hv1 : v1 < K) (hv2 : v2 < K)
    (hcol : oddEdgeColor K u v1 = oddEdgeColor K u v2) : v1 = v2 := by sorry
