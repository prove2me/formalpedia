-- Prove2me | Theorems.hex_53.hex_a2.Thm_MatroidHStarCore_cert_bernstein_k4_s3_u_le_1
-- name    : MatroidHStarCore.cert_bernstein_k4_s3_u_le_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:32:57.788966+00:00
-- url     : https://prove2.me/theorems/53a2d077-6474-5123-b465-e7595e58e187
-- title:
--   Cert bernstein k4 s3 u le 1 (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.cert_bernstein_k4_s3_u_le_1` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L670-L672

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.cert_bernstein_k4_s3_u_le_1 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 9 poly_k4_s3_u_le_1 x (x + y) := by sorry
