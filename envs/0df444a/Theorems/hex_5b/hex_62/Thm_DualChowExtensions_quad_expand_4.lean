-- Prove2me | Theorems.hex_5b.hex_62.Thm_DualChowExtensions_quad_expand_4
-- name    : DualChowExtensions.quad_expand_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:08:43.533136+00:00
-- url     : https://prove2.me/theorems/5b6249ac-b81c-5fb9-a7e0-58cbd4584289
-- title:
--   Quad expand 4: Helper: exact quadratic-form expansion for cleared-denominator nullity-≤3 profiles
-- statement:
--   Helper: exact quadratic-form expansion for cleared-denominator nullity-≤3 profiles.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.quad_expand_4` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L650-L717

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.quad_expand_4 (a0 a1 a2 a3 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3 : Int) :
    (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3) * (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3)
      - (s1 * x1 + s2 * x2 + s3 * x3) * (t0 * x0 + t1 * x1 + t2 * x2 + t3 * x3)
    = (a0 * a0) * (x0 * x0)
      + (2 * a0 * a1 - s1 * t0) * (x0 * x1)
      + (2 * a0 * a2 - s2 * t0) * (x0 * x2)
      + (2 * a0 * a3 - s3 * t0) * (x0 * x3)
      + (a1 * a1 - s1 * t1) * (x1 * x1)
      + (2 * a1 * a2 - s1 * t2 - s2 * t1) * (x1 * x2)
      + (2 * a1 * a3 - s1 * t3 - s3 * t1) * (x1 * x3)
      + (a2 * a2 - s2 * t2) * (x2 * x2)
      + (2 * a2 * a3 - s2 * t3 - s3 * t2) * (x2 * x3)
      + (a3 * a3 - s3 * t3) * (x3 * x3) := by sorry
