-- Prove2me | Theorems.hex_80.hex_d4.Thm_DualChowExtensions_evalP_add
-- name    : DualChowExtensions.evalP_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:07:51.301639+00:00
-- url     : https://prove2.me/theorems/80d4087f-307f-501c-a606-12750664ef9d
-- title:
--   Eval P add (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.evalP_add` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L295-L313

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.evalP_add (x : Int) (p q : List Int) :
    evalP x (polyAdd p q) = evalP x p + evalP x q := by sorry
