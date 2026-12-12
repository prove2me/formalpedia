-- Prove2me | Theorems.hex_95.hex_01.Thm_EigenvalueLocalizationRootGeometry_prodExcept_eq_except2_lt
-- name    : EigenvalueLocalizationRootGeometry.prodExcept_eq_except2_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:01:03.818407+00:00
-- url     : https://prove2.me/theorems/9501588c-2b3c-5674-ad39-942c0ee32389
-- title:
--   Prod Except eq except2 lt (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.prodExcept_eq_except2_lt` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1493-L1501

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.prodExcept_eq_except2_lt (x : Nat → Int) (i j : Nat) :
    ∀ m : Nat, m < j → prodExcept x i m = prodExcept2 x i j m := by sorry
