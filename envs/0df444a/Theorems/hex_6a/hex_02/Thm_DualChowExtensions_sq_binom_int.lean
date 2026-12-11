-- Prove2me | Theorems.hex_6a.hex_02.Thm_DualChowExtensions_sq_binom_int
-- name    : DualChowExtensions.sq_binom_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:08:56.521239+00:00
-- url     : https://prove2.me/theorems/6a025e2d-efa4-5a43-8092-daf0bedd430e
-- title:
--   Sq binom int (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.sq_binom_int` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L727-L740

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.sq_binom_int (A B x y : Int) :
    (A * x + B * y) * (A * x + B * y)
    = (A * A) * (x * x) + (2 * A * B) * (x * y) + (B * B) * (y * y) := by sorry
