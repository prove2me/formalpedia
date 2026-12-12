-- Prove2me | Theorems.hex_d1.hex_d1.Thm_EigenvalueLocalizationRootGeometry_sumPairs_nonneg
-- name    : EigenvalueLocalizationRootGeometry.sumPairs_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:02:34.164065+00:00
-- url     : https://prove2.me/theorems/d1d19a82-33fa-5fe9-b4bd-185983c9ea3f
-- title:
--   Sum Pairs nonneg (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.sumPairs_nonneg` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L223-L230

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.sumPairs_nonneg {g : Nat → Nat → Int} :
    ∀ n : Nat, (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → 0 ≤ sumPairs g n := by sorry
