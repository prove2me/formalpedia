-- Prove2me | Theorems.hex_c5.hex_f4.Thm_ZNReflectionPositivity_sumFin_sub
-- name    : ZNReflectionPositivity.sumFin_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:19:19.285546+00:00
-- url     : https://prove2.me/theorems/c5f49863-2b58-514c-8a76-08717a38c1fb
-- title:
--   Sum Fin sub (ARR-2026-10JJK0VCCS87VTQH)
-- statement:
--   Formalized theorem `ZNReflectionPositivity.sumFin_sub` from **A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance** (`ARR-2026-10JJK0VCCS87VTQH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L243-L249

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.sumFin_sub (N : Nat) (f g : Fin N → Int) :
    sumFin N (fun i => f i - g i) = sumFin N f - sumFin N g := by sorry
