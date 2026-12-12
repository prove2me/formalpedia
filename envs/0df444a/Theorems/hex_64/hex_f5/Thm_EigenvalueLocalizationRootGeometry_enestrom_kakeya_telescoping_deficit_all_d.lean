-- Prove2me | Theorems.hex_64.hex_f5.Thm_EigenvalueLocalizationRootGeometry_enestrom_kakeya_telescoping_deficit_all_d
-- name    : EigenvalueLocalizationRootGeometry.enestrom_kakeya_telescoping_deficit_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:02:46.957742+00:00
-- url     : https://prove2.me/theorems/64f56f38-215c-5254-b6e0-b70b74f2f5c1
-- title:
--   Enestrom kakeya telescoping deficit all d: **Theorem 17** (`enestrom_kakeya_telescoping_deficit_all_d`):
-- statement:
--   **Theorem 17** (`enestrom_kakeya_telescoping_deficit_all_d`):
--       Exact all-degree `d ≥ 1` Enestrom (1893) / Kakeya (1912) telescoping positive deficit identity
--       for `P(z) = ∑_{k=0}^d a_k z^k` and `r = |z| > 1`:
--       `a_d * r^{d+1} - a_0 - ∑_{k=1}^d (a_k - a_{k-1}) * r^k
--        = a_d * (r - 1) * r^d + a_0 * (r^d - 1) + ∑_{k=1}^{d-1} (a_k - a_{k-1}) * (r^d - r^k) > 0`
--       whenever `0 < a_0 ≤ a_1 ≤ ... ≤ a_d` and `r > 1`, certifying all roots lie in `|z| ≤ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.enestrom_kakeya_telescoping_deficit_all_d` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1080-L1150

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.enestrom_kakeya_telescoping_deficit_all_d (a : Nat → Int) (r : Int) (d : Nat) (hd : 1 ≤ d) :
    a d * r ^ (d + 1) - a 0 - sum1 (fun k => (a k - a (k - 1)) * r ^ k) d
      = a d * (r - 1) * r ^ d + a 0 * (r ^ d - 1)
        + sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1) ∧
    (1 < r → 0 < a 0 → (∀ k, k < d → a k ≤ a (k + 1)) →
      a 0 + sum1 (fun k => (a k - a (k - 1)) * r ^ k) d < a d * r ^ (d + 1)) := by sorry
