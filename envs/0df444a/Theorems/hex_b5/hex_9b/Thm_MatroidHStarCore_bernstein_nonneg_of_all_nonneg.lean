-- Prove2me | Theorems.hex_b5.hex_9b.Thm_MatroidHStarCore_bernstein_nonneg_of_all_nonneg
-- name    : MatroidHStarCore.bernstein_nonneg_of_all_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:32:49.551799+00:00
-- url     : https://prove2.me/theorems/b59bae4b-ef8d-5553-a3a0-7efdfea74087
-- title:
--   Bernstein nonneg of all nonneg: Universal Bernstein nonnegativity theorem: if every Bernstein weight of `p`
-- statement:
--   Universal Bernstein nonnegativity theorem: if every Bernstein weight of `p`
--       is nonnegative, then `evalHomog D p x (x + y) >= 0` for ALL `x >= 0, y >= 0`
--       (equivalently, `P(w) >= 0` for every rational/real `w = x / (x + y) in [0, 1]`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.bernstein_nonneg_of_all_nonneg` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L624-L642

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.bernstein_nonneg_of_all_nonneg (D : Nat) (p : List Int)
    (hall : (bernsteinWeights D p).all (fun v => decide (0 ≤ v)) = true)
    (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog D p x (x + y) := by sorry
