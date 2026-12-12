-- Prove2me | Theorems.hex_bd.hex_8e.Thm_MatroidHStarCore_k3_n6_disc_identity
-- name    : MatroidHStarCore.k3_n6_disc_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:30:14.361739+00:00
-- url     : https://prove2.me/theorems/bd8e172c-a438-54e5-b94b-efa8b3fb8552
-- title:
--   K3 n6 disc identity: Exact discriminant identity for the reduced quadratic of `h*(M(3, 6, lam); z)`:
-- statement:
--   Exact discriminant identity for the reduced quadratic of `h*(M(3, 6, lam); z)`:
--       `(14 - lam)^2 - 4*(34 - 4*lam) = (lam - 6)^2 + 24 >= 24 > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.k3_n6_disc_identity` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L346-L353

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.k3_n6_disc_identity (lam : Int) :
    (14 - lam) ^ 2 - 4 * (34 - 4 * lam) = (lam - 6) ^ 2 + 24 := by sorry
