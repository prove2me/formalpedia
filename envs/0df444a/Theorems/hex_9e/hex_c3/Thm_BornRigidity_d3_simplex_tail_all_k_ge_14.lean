-- Prove2me | Theorems.hex_9e.hex_c3.Thm_BornRigidity_d3_simplex_tail_all_k_ge_14
-- name    : BornRigidity.d3_simplex_tail_all_k_ge_14
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:17.566056+00:00
-- url     : https://prove2.me/theorems/9ec360b5-5618-51d4-829f-55050939e2c8
-- title:
--   D3 simplex tail all k ge 14: Theorem 12: Non-asymptotic tail certificate for d = 3 regular 4-simplex:
-- statement:
--   Theorem 12: Non-asymptotic tail certificate for d = 3 regular 4-simplex:
--       for EVERY k >= 14, (9/4) * (1 - 3 / ((k+1)*(8/9))) > 77/45.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.d3_simplex_tail_all_k_ge_14` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L376-L380

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.d3_simplex_tail_all_k_ge_14 (k : Nat) (hk : k >= 14) :
    97 * 32 * (k + 1) > 180 * 243 := by sorry
