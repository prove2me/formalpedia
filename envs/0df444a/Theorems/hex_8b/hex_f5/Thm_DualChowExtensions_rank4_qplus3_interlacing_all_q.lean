-- Prove2me | Theorems.hex_8b.hex_f5.Thm_DualChowExtensions_rank4_qplus3_interlacing_all_q
-- name    : DualChowExtensions.rank4_qplus3_interlacing_all_q
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:10:16.146255+00:00
-- url     : https://prove2.me/theorems/8bf5c4f2-b195-5269-92a4-933d3df25fdd
-- title:
--   Rank4 qplus3 interlacing all q: **Theorem 3B (Q^+(3, q) All-q Exact Interlacing & β(1,3)-Only Failure):**
-- statement:
--   **Theorem 3B (Q^+(3, q) All-q Exact Interlacing & β(1,3)-Only Failure):**
--       For the hyperbolic quadric `Q^+(3, q)` (working with exact integer polynomials `2 * β`):
--       - For ALL `q ≥ 2`, BOTH `β(1,2,3)*β(2) < β(2,3)*β(1,2)` AND full interlacing hold strictly;
--       - For ALL `q ≥ 5`, the `β(1,3)`-only bound FAILS strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.rank4_qplus3_interlacing_all_q` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L462-L496

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.rank4_qplus3_interlacing_all_q (q : Int) (hq : 2 ≤ q) :
    let b2   := evalP q [2, 4, 1, 2, 1]
    let b12  := evalP q [0, 0, 3, 2, 1]
    let b13  := evalP q [0, 0, 4, 4, 2]
    let b23  := evalP q [0, 2, 2, -1, 2, 1]
    let b123 := evalP q [0, 0, 0, 1, 0, 1]
    b123 * b2 < b23 * b12
    ∧ b123 * b2 < (b23 + b13) * b12
    ∧ (5 ≤ q → b13 * b12 < b123 * b2) := by sorry
