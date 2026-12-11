-- Prove2me | Theorems.hex_70.hex_db.Thm_BornRigidity_d3_simplex_finite_degrees
-- name    : BornRigidity.d3_simplex_finite_degrees
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:08.856872+00:00
-- url     : https://prove2.me/theorems/70dbbe7c-7cbb-5021-8675-edb168cdf6bf
-- title:
--   D3 simplex finite degrees: Theorem 11: Exact kernel-checked verification of g_k^{simp}(3) for all 0 <= k <= 13:
-- statement:
--   Theorem 11: Exact kernel-checked verification of g_k^{simp}(3) for all 0 <= k <= 13:
--       g_0 = 9, g_1 = 0, g_4 = 77/45, and g_k >= 77/45 for all 2 <= k <= 13.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.d3_simplex_finite_degrees` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L365-L374

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.d3_simplex_finite_degrees :
    let gs := gSimp3Seq 13
    let target := qNorm 77 45
    listGetQ gs 0 == qOfNat 9 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 4 == target ∧
    (List.range 12).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by sorry
