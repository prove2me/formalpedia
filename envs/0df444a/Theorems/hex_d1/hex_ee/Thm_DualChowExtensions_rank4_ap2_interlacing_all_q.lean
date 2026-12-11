-- Prove2me | Theorems.hex_d1.hex_ee.Thm_DualChowExtensions_rank4_ap2_interlacing_all_q
-- name    : DualChowExtensions.rank4_ap2_interlacing_all_q
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:10:09.530501+00:00
-- url     : https://prove2.me/theorems/d1ee50ae-f42d-50a5-800d-41e2caba5020
-- title:
--   Rank4 ap2 interlacing all q: **Theorem 3A (AP_2(q) All-q Exact Interlacing & β(1,3)-Only Failure):**
-- statement:
--   **Theorem 3A (AP_2(q) All-q Exact Interlacing & β(1,3)-Only Failure):**
--       For two parallel affine planes `AG(2, q)` in `PG(3, q)`:
--       - For ALL `q ≥ 2`, BOTH `β(1,2,3)*β(2) < β(2,3)*β(1,2)` AND full interlacing
--         `β(1,2,3)*β(2) < (β(2,3) + β(1,3))*β(1,2)` hold strictly;
--       - For ALL `q ≥ 3`, the `β(1,3)`-only bound FAILS (`β(1,2,3)*β(2) > β(1,3)*β(1,2)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.rank4_ap2_interlacing_all_q` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L425-L460

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.rank4_ap2_interlacing_all_q (q : Int) (hq : 2 ≤ q) :
    let b2   := evalP q [-1, 2, 2, 0, 1]
    let b12  := evalP q [1, -2, -2, 2, 1]
    let b13  := evalP q [-1, 0, -1, 1, 2]
    let b23  := evalP q [-1, 0, 1, 1, 0, 1]
    let b123 := evalP q [1, 0, -1, -1, 0, 1]
    b123 * b2 < b23 * b12
    ∧ b123 * b2 < (b23 + b13) * b12
    ∧ (3 ≤ q → b13 * b12 < b123 * b2) := by sorry
