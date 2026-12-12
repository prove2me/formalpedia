-- Prove2me | Theorems.hex_8d.hex_55.Thm_NoncommutativeTraceGeometry_gt_anti_orthogonal_leading_bias
-- name    : NoncommutativeTraceGeometry.gt_anti_orthogonal_leading_bias
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:14:01.550883+00:00
-- url     : https://prove2.me/theorems/8d551576-9774-5cc7-9884-28c34e7f1f19
-- title:
--   Gt anti orthogonal leading bias: Theorem 4.1(b3): Exact consistent fourth-order Taylor expansion of the anti-orthogonal bias:
-- statement:
--   Theorem 4.1(b3): Exact consistent fourth-order Taylor expansion of the anti-orthogonal bias:
--       45 * [(2*a^4/15 + 2*b^4/15 + a^2*b^2/9) - 2*(a^2+b^2)^2/15] = -7 * a^2 * b^2 < 0 for a, b != 0
--       (and vanishes identically whenever a = 0 or b = 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.gt_anti_orthogonal_leading_bias` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L386-L406

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.gt_anti_orthogonal_leading_bias (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    6 * (a ^ 2 + b ^ 2) ^ 2 - (6 * a ^ 4 + 6 * b ^ 4 + 5 * a ^ 2 * b ^ 2) = 7 * a ^ 2 * b ^ 2 ∧
    0 < 6 * (a ^ 2 + b ^ 2) ^ 2 - (6 * a ^ 4 + 6 * b ^ 4 + 5 * a ^ 2 * b ^ 2) := by sorry
