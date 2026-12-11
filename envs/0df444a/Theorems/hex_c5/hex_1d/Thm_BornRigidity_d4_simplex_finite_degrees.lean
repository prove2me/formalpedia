-- Prove2me | Theorems.hex_c5.hex_1d.Thm_BornRigidity_d4_simplex_finite_degrees
-- name    : BornRigidity.d4_simplex_finite_degrees
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:31:46.446951+00:00
-- url     : https://prove2.me/theorems/c51d715b-7073-5676-b0d3-614bd3b25a44
-- title:
--   D4 simplex finite degrees: Theorem 8: Exact kernel-checked verification of g_k^{simp}(4) for all 0 <= k <= 10:
-- statement:
--   Theorem 8: Exact kernel-checked verification of g_k^{simp}(4) for all 0 <= k <= 10:
--       g_0 = 16, g_1 = 0, g_6 = 22018975/7340032, and g_k >= 22018975/7340032 for all 2 <= k <= 10.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.d4_simplex_finite_degrees` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L329-L338

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.d4_simplex_finite_degrees :
    let gs := gSimp4Seq 10
    let target := qNorm 22018975 7340032
    listGetQ gs 0 == qOfNat 16 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 6 == target ∧
    (List.range 9).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by sorry
