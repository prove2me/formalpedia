-- Prove2me | Theorems.hex_d3.hex_35.Thm_DualChowExtensions_evalP_scale
-- name    : DualChowExtensions.evalP_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:08:09.049589+00:00
-- url     : https://prove2.me/theorems/d3359556-c60b-531c-a60b-b605a9c27efa
-- title:
--   Eval P scale (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.evalP_scale` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L330-L338

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.evalP_scale (x c : Int) (p : List Int) :
    evalP x (polyScale c p) = c * evalP x p := by sorry
