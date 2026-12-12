-- Prove2me | Theorems.hex_65.hex_f4.Thm_NoncommutativeTraceGeometry_carlson_taylor_coeff_positivity
-- name    : NoncommutativeTraceGeometry.carlson_taylor_coeff_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:12:54.999514+00:00
-- url     : https://prove2.me/theorems/65f45928-0d27-518f-b2d7-6fae05ab8d64
-- title:
--   Carlson taylor coeff positivity (ARR-2026-5GEASVF4F98QS8D2)
-- statement:
--   Formalized theorem `NoncommutativeTraceGeometry.carlson_taylor_coeff_positivity` from **Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry** (`ARR-2026-5GEASVF4F98QS8D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L608-L619

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.carlson_taylor_coeff_positivity :
    ∀ n : Nat,
      carlsonCoeffSum n = (n + 1) * (n + 2) ∧
      3 < 2 * (n + 2) + 1 ∧
      (2 * (n + 2) + 1) - 3 = 2 * ((n + 2) - 1) := by sorry
