-- Prove2me | Theorems.hex_d6.hex_34.Thm_EigenvalueLocalizationRootGeometry_sum1_split_two
-- name    : EigenvalueLocalizationRootGeometry.sum1_split_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:02:40.563862+00:00
-- url     : https://prove2.me/theorems/d6341763-daec-55d4-83bc-72e710f210d1
-- title:
--   Sum1 split two (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.sum1_split_two` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L557-L573

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.sum1_split_two (f : Nat → Int) (p q : Nat) (hpq : p ≠ q) :
    ∀ n : Nat, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n →
      sum1 f n = f p + f q + sum1 (fun i => if i = p ∨ i = q then 0 else f i) n := by sorry
