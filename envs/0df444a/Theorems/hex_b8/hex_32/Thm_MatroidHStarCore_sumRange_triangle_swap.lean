-- Prove2me | Theorems.hex_b8.hex_32.Thm_MatroidHStarCore_sumRange_triangle_swap
-- name    : MatroidHStarCore.sumRange_triangle_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:32:22.93075+00:00
-- url     : https://prove2.me/theorems/b83264b2-61dd-5957-ab92-6b4de9d9384d
-- title:
--   Sum Range triangle swap: Double-sum index swap on a triangle `0 <= i <= j <= D`
-- statement:
--   Double-sum index swap on a triangle `0 <= i <= j <= D`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.sumRange_triangle_swap` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L552-L580

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.sumRange_triangle_swap (D : Nat) (F : Nat → Nat → Int) :
    sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r => F i (i + r))) =
    sumRange (D + 1) (fun j => sumRange (j + 1) (fun i => F i j)) := by sorry
