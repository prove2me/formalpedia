-- Prove2me | Theorems.hex_c4.hex_0a.Thm_MatroidHStarCore_cert_bernstein_k5_s4_u_le_1
-- name    : MatroidHStarCore.cert_bernstein_k5_s4_u_le_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:33:15.884481+00:00
-- url     : https://prove2.me/theorems/c40a2429-23e0-5235-8088-452bdcf84980
-- title:
--   Cert bernstein k5 s4 u le 1 (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.cert_bernstein_k5_s4_u_le_1` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L682-L684

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.cert_bernstein_k5_s4_u_le_1 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 12 poly_k5_s4_u_le_1 x (x + y) := by sorry
