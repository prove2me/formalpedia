-- Prove2me | Theorems.hex_49.hex_1b.Thm_ZNReflectionPositivity_hermite_closed_forms_2_3_4
-- name    : ZNReflectionPositivity.hermite_closed_forms_2_3_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:19:24.889725+00:00
-- url     : https://prove2.me/theorems/491b52e3-8648-54fb-94ae-9127da0a315c
-- title:
--   Hermite closed forms 2 3 4: Theorem 8 (Exact Hermite Polynomial Values & Critical Polynomials for m = 2, 3, 4):
-- statement:
--   Theorem 8 (Exact Hermite Polynomial Values & Critical Polynomials for m = 2, 3, 4):
--       Certifies the exact algebraic equations determining c_4^* = c_5^* = -1/4,
--       c_6^* = c_7^* = -1/12, and c_8^* = c_9^* = -(3 - sqrt(6))/12.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.hermite_closed_forms_2_3_4` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L288-L295

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.hermite_closed_forms_2_3_4 (x : Int) :
    hermiteHe 2 x = x ^ 2 - 1 ∧
    hermiteHe 3 x = x ^ 3 - 3 * x ∧
    hermiteHe 4 x = x ^ 4 - 6 * x ^ 2 + 3 := by sorry
