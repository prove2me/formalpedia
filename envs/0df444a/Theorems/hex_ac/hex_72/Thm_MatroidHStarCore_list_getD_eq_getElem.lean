-- Prove2me | Theorems.hex_ac.hex_72.Thm_MatroidHStarCore_list_getD_eq_getElem
-- name    : MatroidHStarCore.list_getD_eq_getElem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:29.792574+00:00
-- url     : https://prove2.me/theorems/ac7260d4-413f-55cf-8327-ff84508126d9
-- title:
--   List get D eq get Elem: Helper: `getD` at an in-bounds index equals `getElem`
-- statement:
--   Helper: `getD` at an in-bounds index equals `getElem`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.list_getD_eq_getElem` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L486-L491

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.list_getD_eq_getElem (l : List Int) (i : Nat) (hi : i < l.length) :
    l.getD i 0 = l[i] := by sorry
