-- Prove2me | Theorems.hex_82.hex_25.Thm_ZNReflectionPositivity_sumFin_swap
-- name    : ZNReflectionPositivity.sumFin_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:20:00.499285+00:00
-- url     : https://prove2.me/theorems/8225ea07-5a03-5ea7-b835-eb263129a3a3
-- title:
--   Sum Fin swap (ARR-2026-10JJK0VCCS87VTQH)
-- statement:
--   Formalized theorem `ZNReflectionPositivity.sumFin_swap` from **A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance** (`ARR-2026-10JJK0VCCS87VTQH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L99-L108

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.sumFin_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by sorry
