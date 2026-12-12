-- Prove2me | Theorems.hex_a1.hex_b3.Thm_NoncommutativeTraceGeometry_heinz_quarter_exact_kantorovich_constant
-- name    : NoncommutativeTraceGeometry.heinz_quarter_exact_kantorovich_constant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:13:41.887394+00:00
-- url     : https://prove2.me/theorems/a1b307a0-e61f-5b02-a92d-642465ddbe79
-- title:
--   Heinz quarter exact kantorovich constant: Theorem 3.1(a2): Exact algebraic specialization of the Heinz-Frobenius lower constant at nu = 1/4:
-- statement:
--   Theorem 3.1(a2): Exact algebraic specialization of the Heinz-Frobenius lower constant at nu = 1/4:
--       c_low(k, 1/4) = sqrt(k) / (sqrt(k) + 1)^2 = 1 / (4 * K(sqrt(k))) <= 1/4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.heinz_quarter_exact_kantorovich_constant` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L215-L239

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.heinz_quarter_exact_kantorovich_constant
    (r s : Int) (hr : 0 < r) (hs : 0 < s) :
    let k := r ^ 2
    let s2 := s ^ 2
    (r - s) ^ 2 * r * s * (r + s) ^ 2 = r * s * (k - s2) ^ 2 ∧
    0 < 4 * r * s ∧
    4 * r * s ≤ (r + s) ^ 2 ∧
    (r ≠ s → 4 * r * s < (r + s) ^ 2) := by sorry
