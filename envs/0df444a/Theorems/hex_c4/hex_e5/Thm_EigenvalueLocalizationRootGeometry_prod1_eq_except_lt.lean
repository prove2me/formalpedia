-- Prove2me | Theorems.hex_c4.hex_e5.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_except_lt
-- name    : EigenvalueLocalizationRootGeometry.prod1_eq_except_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:00:54.493217+00:00
-- url     : https://prove2.me/theorems/c4e511f5-0b5d-5635-b7c6-2a8bb7827d08
-- title:
--   Prod1 eq except lt (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.prod1_eq_except_lt` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1474-L1481

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.prod1_eq_except_lt (x : Nat → Int) (idx : Nat) :
    ∀ m : Nat, m < idx → prod1 x m = prodExcept x idx m := by sorry
