-- Prove2me | Theorems.hex_7a.hex_ed.Thm_GrassmannianExcessCore_cubic_slice_all_d_ge_4_nonneg
-- name    : GrassmannianExcessCore.cubic_slice_all_d_ge_4_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:32:09.343927+00:00
-- url     : https://prove2.me/theorems/7aed6917-9251-52f5-bcc4-20bfcdca7bde
-- title:
--   Cubic slice all d ge 4 nonneg: Theorem 5 (Universal Cubic-Slice s = 3 Nonnegativity for ALL d >= 4):
-- statement:
--   Theorem 5 (Universal Cubic-Slice s = 3 Nonnegativity for ALL d >= 4):
--       For s = 3 (6*N_{3,d} = d(d+1)(d+2), 2*B_{3,d} = (d+1)(d+2)) and r = d + 1:
--         6*Delta_{d,3}(d+1) = (d - 4)^4 + 17*(d - 4)^3 + 92*(d - 4)^2 + 160*(d - 4) >= 0
--       for EVERY d >= 4 (exact zero boundary at d = 4, r = 5, and strictly >= 270 > 0 for all d >= 5)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GrassmannianExcessCore.cubic_slice_all_d_ge_4_nonneg` from `lean/GrassmannianExcessCore.lean` (`ARR-2026-2EBT4N7F5V82ARKK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Threshold Analysis of the Grassmannian Dimension-Count Inequality Delta_{d,s}(r) >= 0 for Maximal-Hilbert Artinian Quotients: Reflection Symmetry, Planar SOS Ob", AIRR.SCIENCE record ARR-2026-2EBT4N7F5V82ARKK, https://airr.science/papers/ARR-2026-2EBT4N7F5V82ARKK/ — lean/GrassmannianExcessCore.lean#L173-L203

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem GrassmannianExcessCore.cubic_slice_all_d_ge_4_nonneg (d : Int) (hd : 4 ≤ d) :
    let u := d - 4
    (sixDeltaCubic d (d + 1) = u * u * u * u + 17 * (u * u * u) + 92 * (u * u) + 160 * u) ∧
    (0 ≤ sixDeltaCubic d (d + 1)) ∧
    (5 ≤ d → 270 ≤ sixDeltaCubic d (d + 1)) := by sorry
