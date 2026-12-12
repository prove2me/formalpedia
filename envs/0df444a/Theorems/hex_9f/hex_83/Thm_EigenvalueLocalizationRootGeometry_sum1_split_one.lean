-- Prove2me | Theorems.hex_9f.hex_83.Thm_EigenvalueLocalizationRootGeometry_sum1_split_one
-- name    : EigenvalueLocalizationRootGeometry.sum1_split_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:01:25.203335+00:00
-- url     : https://prove2.me/theorems/9f83a9fb-4378-5318-a683-a390304cf0b9
-- title:
--   Sum1 split one (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.sum1_split_one` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L195-L207

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.sum1_split_one (f : Nat → Int) (idx : Nat) :
    ∀ n : Nat, 1 ≤ idx → idx ≤ n →
      sum1 f n = f idx + sum1 (fun i => if i = idx then 0 else f i) n := by sorry
