-- Prove2me | Theorems.hex_cc.hex_1d.Thm_DualChowExtensions_rank4_hermitian3_interlacing_all_q
-- name    : DualChowExtensions.rank4_hermitian3_interlacing_all_q
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:10:22.1435+00:00
-- url     : https://prove2.me/theorems/cc1d0698-e240-5375-83ea-697e75bb59b6
-- title:
--   Rank4 hermitian3 interlacing all q: **Theorem 3C (Hermitian Surface H(3, q^2) All-q Exact Interlacing & β(1,3)-Only Failure):**
-- statement:
--   **Theorem 3C (Hermitian Surface H(3, q^2) All-q Exact Interlacing & β(1,3)-Only Failure):**
--       For the Hermitian surface `H(3, q^2)` in `PG(3, q^2)`:
--       - For ALL `q ≥ 2`, BOTH `β(1,2,3)*β(2) < β(2,3)*β(1,2)` (with `1 - 1/q^2` sharpness!)
--         AND full interlacing (with `1 - 1/q` sharpness!) hold strictly;
--       - For ALL `q ≥ 3`, the `β(1,3)`-only bound FAILS strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.rank4_hermitian3_interlacing_all_q` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L498-L533

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.rank4_hermitian3_interlacing_all_q (q : Int) (hq : 2 ≤ q) :
    let b2   := evalP q [0, 1, 0, 1, 2, -1, 2, -1, 1]
    let b12  := evalP q [0, 0, 0, 0, 0, 1, 0, 2, -1, 1]
    let b13  := evalP q [0, 0, 0, 0, 1, 1, 0, 2, 0, 1]
    let b23  := evalP q [0, 0, 0, 1, -1, 1, 1, -1, 2, -1, 1]
    let b123 := evalP q [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1]
    b123 * b2 < b23 * b12
    ∧ b123 * b2 < (b23 + b13) * b12
    ∧ (3 ≤ q → b13 * b12 < b123 * b2) := by sorry
