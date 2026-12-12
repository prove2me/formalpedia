-- Prove2me | Theorems.hex_90.hex_7a.Thm_NoncommutativeTraceGeometry_sq_pos
-- name    : NoncommutativeTraceGeometry.sq_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:11:48.896058+00:00
-- url     : https://prove2.me/theorems/907a9d3b-ee65-5d1c-8d16-f734f5d1ce3c
-- title:
--   Sq pos (ARR-2026-5GEASVF4F98QS8D2)
-- statement:
--   Formalized theorem `NoncommutativeTraceGeometry.sq_pos` from **Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry** (`ARR-2026-5GEASVF4F98QS8D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L21-L24

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.sq_pos {a : Int} (ha : 0 < a) : 0 < a ^ 2 := by sorry
