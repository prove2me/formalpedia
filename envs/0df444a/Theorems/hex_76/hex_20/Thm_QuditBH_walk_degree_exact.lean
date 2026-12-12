-- Prove2me | Theorems.hex_76.hex_20.Thm_QuditBH_walk_degree_exact
-- name    : QuditBH.walk_degree_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:57:19.294655+00:00
-- url     : https://prove2.me/theorems/76209ac7-f8ad-55bb-83dc-08c3d61312b7
-- title:
--   Walk degree exact: Exact degree partition: for ALL `d >= 2`, `walkM d >= 1`, `walkK d >= 1`,
-- statement:
--   Exact degree partition: for ALL `d >= 2`, `walkM d >= 1`, `walkK d >= 1`,
--       and `walkM d + walkK d = d`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.walk_degree_exact` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L382-L387

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.walk_degree_exact (d : Nat) (hd : 2 <= d) :
    1 <= walkM d ∧ 1 <= walkK d ∧ walkM d + walkK d = d := by sorry
