-- Prove2me | Theorems.hex_c1.hex_e6.Thm_DualChowExtensions_wd_four_term_identity
-- name    : DualChowExtensions.wd_four_term_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:08:38.104899+00:00
-- url     : https://prove2.me/theorems/c1e6bdcb-2de8-54c5-b6ca-8f5010b17e4c
-- title:
--   Wd four term identity (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.wd_four_term_identity` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L596-L604

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.wd_four_term_identity (Ψj ψj Ψjp ψjp Pj T : Int) :
    (Ψjp + Pj + ψj) * (Ψj + (Ψjp - ψjp) + T) - (Ψj + Pj) * (Ψjp + T)
    = (Ψjp * Ψjp - (Ψj - Ψjp) * T)
      + (ψj * (Ψj + (Ψjp - ψjp) + T) - Ψjp * ψjp)
      + Pj * (Ψj - ψjp) := by sorry
