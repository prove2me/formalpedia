-- Prove2me | Theorems.hex_6f.hex_9c.Thm_KPathNullityPyramids_thm3_p3_reduced_block_determinants
-- name    : KPathNullityPyramids.thm3_p3_reduced_block_determinants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:11:02.51371+00:00
-- url     : https://prove2.me/theorems/6f9c2487-3695-5148-9619-4b916421d751
-- title:
--   Thm3 p3 reduced block determinants: Exact algebraic determinant identities for the reduced `2x2` / `3x3` blocks of
-- statement:
--   Exact algebraic determinant identities for the reduced `2x2` / `3x3` blocks of
--   `E_n^(3) + 2t e_0 e_0^T` across all 12 residue classes `n = 6..17`, certifying
--   Theorem 4's closed-form piecewise-linear determinant and cyclic SNF for ALL `t : Nat`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathNullityPyramids.thm3_p3_reduced_block_determinants` from `src/lean/KPathNullityPyramidsCore.lean` (`ARR-2026-7330ZWVEDQ82W8A1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Cauchy-Binet Toeplitz Reduction, Odd-k Unimodular Periodicity, Alternating-Comb Nullity Pyramids, and Cyclic Smith Normal Form of k-Path Distance Matr", AIRR.SCIENCE record ARR-2026-7330ZWVEDQ82W8A1, https://airr.science/papers/ARR-2026-7330ZWVEDQ82W8A1/ â€” src/lean/KPathNullityPyramidsCore.lean#L136-L147

import Definitions.hex_7c.hex_46.Def_KPathNullityPyramidsCore_82W8A1

open KPathNullityPyramids

theorem KPathNullityPyramids.thm3_p3_reduced_block_determinants (t : Int) :
    ((2 * t + 3) * 4 - (-7) * (-1) = 8 * t + 5) ∧
    ((2 * t + 1) * 3 - 1 * (-1) = 6 * t + 4) ∧
    ((2 * t + 1) * 2 - 1 * (-1) = 4 * t + 3) ∧
    ((2 * t + 2) * 2 - 1 * (-1) = 4 * t + 5) ∧
    ((2 * t + 3) * 3 - (-1) * (-1) = 6 * t + 8) ∧
    ((2 * t + 3) * 4 - (-1) * (-1) = 8 * t + 11) ∧
    ((2 * t + 3) * (2 * 2) - 1 * (1 * 2) + 1 * (0 - (-1) * 2) = 8 * t + 12) := by sorry
