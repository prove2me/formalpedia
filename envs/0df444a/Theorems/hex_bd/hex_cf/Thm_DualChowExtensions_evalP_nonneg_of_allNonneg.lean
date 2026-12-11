-- Prove2me | Theorems.hex_bd.hex_cf.Thm_DualChowExtensions_evalP_nonneg_of_allNonneg
-- name    : DualChowExtensions.evalP_nonneg_of_allNonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:08:14.723063+00:00
-- url     : https://prove2.me/theorems/bdcf3059-de14-5c82-8dad-61510dfa123f
-- title:
--   Eval P nonneg of all Nonneg (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.evalP_nonneg_of_allNonneg` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L383-L399

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.evalP_nonneg_of_allNonneg (t : Int) (ht : 0 ≤ t) (p : List Int)
    (h : allNonneg p = true) : 0 ≤ evalP t p := by sorry
