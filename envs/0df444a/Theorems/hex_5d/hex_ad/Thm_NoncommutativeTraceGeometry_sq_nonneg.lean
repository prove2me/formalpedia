-- Prove2me | Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg
-- name    : NoncommutativeTraceGeometry.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:11:37.767779+00:00
-- url     : https://prove2.me/theorems/5dadb789-95a0-591e-bae6-8bcdd5e5871f
-- title:
--   Sq nonneg (ARR-2026-5GEASVF4F98QS8D2)
-- statement:
--   Formalized theorem `NoncommutativeTraceGeometry.sq_nonneg` from **Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry** (`ARR-2026-5GEASVF4F98QS8D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L12-L19

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.sq_nonneg (a : Int) : 0 ≤ a ^ 2 := by sorry
