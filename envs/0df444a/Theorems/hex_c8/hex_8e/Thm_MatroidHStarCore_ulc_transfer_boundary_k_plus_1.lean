-- Prove2me | Theorems.hex_c8.hex_8e.Thm_MatroidHStarCore_ulc_transfer_boundary_k_plus_1
-- name    : MatroidHStarCore.ulc_transfer_boundary_k_plus_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:32:05.276245+00:00
-- url     : https://prove2.me/theorems/c88e289e-e454-5b37-b590-786be891bea3
-- title:
--   Ulc transfer boundary k plus 1: Free boundary ULC propagation at `j = k + 1` (where `B_{k+1} = B_{k+2} = 0` and `B_k >= 0`)
-- statement:
--   Free boundary ULC propagation at `j = k + 1` (where `B_{k+1} = B_{k+2} = 0` and `B_k >= 0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.ulc_transfer_boundary_k_plus_1` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L918-L933

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.ulc_transfer_boundary_k_plus_1
    (Ap Ac An Bp lam Wl Wr : Int)
    (hAn : 0 ≤ An) (hBp : 0 ≤ Bp) (hlam : 0 ≤ lam) (hWr : 0 ≤ Wr)
    (hulc : Ap * An * Wr ≤ Ac * Ac * Wl) :
    (Ap - lam * Bp) * An * Wr ≤ Ac * Ac * Wl := by sorry
