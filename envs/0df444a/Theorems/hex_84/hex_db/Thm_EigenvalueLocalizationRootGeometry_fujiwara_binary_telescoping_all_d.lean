-- Prove2me | Theorems.hex_84.hex_db.Thm_EigenvalueLocalizationRootGeometry_fujiwara_binary_telescoping_all_d
-- name    : EigenvalueLocalizationRootGeometry.fujiwara_binary_telescoping_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:01:53.563813+00:00
-- url     : https://prove2.me/theorems/84dba16a-5212-5134-bc59-3ae369987285
-- title:
--   Fujiwara binary telescoping all d: **Theorem 20** (`fujiwara_binary_telescoping_all_d`):
-- statement:
--   **Theorem 20** (`fujiwara_binary_telescoping_all_d`):
--       Exact all-degree `d ≥ 1` Fujiwara (1916) binary telescoping identity (cleared by `2^d`):
--       `sum1 (fun k => 2 ^ (d - k)) (d - 1) + 2 = 2 ^ d`,
--       certifying `∑_{k=1}^{d-1} 2^{-k} + 2 * 2^{-d} = 1` for every degree `d ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.fujiwara_binary_telescoping_all_d` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1214-L1242

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.fujiwara_binary_telescoping_all_d :
    ∀ d : Nat, 1 ≤ d → sum1 (fun k => (2 : Int) ^ (d - k)) (d - 1) + 2 = (2 : Int) ^ d := by sorry
