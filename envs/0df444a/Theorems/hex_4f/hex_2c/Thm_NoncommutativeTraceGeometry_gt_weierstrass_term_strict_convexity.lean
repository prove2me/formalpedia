-- Prove2me | Theorems.hex_4f.hex_2c.Thm_NoncommutativeTraceGeometry_gt_weierstrass_term_strict_convexity
-- name    : NoncommutativeTraceGeometry.gt_weierstrass_term_strict_convexity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:12:32.106409+00:00
-- url     : https://prove2.me/theorems/4f2ccaef-dab0-5951-b640-219385724344
-- title:
--   Gt weierstrass term strict convexity: Theorem 4.1(b2): Termwise strict convexity of the Weierstrass product for ln(tanh(sqrt u)/sqrt u):
-- statement:
--   Theorem 4.1(b2): Termwise strict convexity of the Weierstrass product for ln(tanh(sqrt u)/sqrt u):
--       for all u >= 0 and 0 < a < b, (u + a)^2 < (u + b)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.gt_weierstrass_term_strict_convexity` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L377-L384

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.gt_weierstrass_term_strict_convexity
    (u a b : Int) (hu : 0 ≤ u) (ha : 0 < a) (hab : a < b) :
    (u + a) ^ 2 < (u + b) ^ 2 := by sorry
