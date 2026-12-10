-- Prove2me | Theorems.hex_b9.hex_09.Thm_ZNReflectionPositivity_int_sq_nonneg
-- name    : ZNReflectionPositivity.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:18:42.475075+00:00
-- url     : https://prove2.me/theorems/b909630b-a547-51b5-912c-50d0c5b2762f
-- title:
--   Int sq nonneg (ARR-2026-10JJK0VCCS87VTQH)
-- statement:
--   Formalized theorem `ZNReflectionPositivity.int_sq_nonneg` from **A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance** (`ARR-2026-10JJK0VCCS87VTQH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L113-L120

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.int_sq_nonneg (z : Int) : 0 ≤ z * z := by sorry
