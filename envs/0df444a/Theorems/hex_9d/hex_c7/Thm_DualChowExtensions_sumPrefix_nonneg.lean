-- Prove2me | Theorems.hex_9d.hex_c7.Thm_DualChowExtensions_sumPrefix_nonneg
-- name    : DualChowExtensions.sumPrefix_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:07:13.753005+00:00
-- url     : https://prove2.me/theorems/9dc76538-b38b-5450-8f99-cdeb18923e50
-- title:
--   Sum Prefix nonneg (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.sumPrefix_nonneg` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L109-L117

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.sumPrefix_nonneg (f : Nat → Int) (n : Nat)
    (hf : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sumPrefix f n := by sorry
