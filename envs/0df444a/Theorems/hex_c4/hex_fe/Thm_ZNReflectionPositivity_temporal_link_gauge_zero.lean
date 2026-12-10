-- Prove2me | Theorems.hex_c4.hex_fe.Thm_ZNReflectionPositivity_temporal_link_gauge_zero
-- name    : ZNReflectionPositivity.temporal_link_gauge_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:19:01.699758+00:00
-- url     : https://prove2.me/theorems/c4fe0241-7a72-554e-93d6-a1541d3ad0c8
-- title:
--   Temporal link gauge zero (ARR-2026-10JJK0VCCS87VTQH)
-- statement:
--   Formalized theorem `ZNReflectionPositivity.temporal_link_gauge_zero` from **A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance** (`ARR-2026-10JJK0VCCS87VTQH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L195-L198

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.temporal_link_gauge_zero (N u_perp l_plus : Int) :
    (u_perp + l_plus - (u_perp + l_plus)) % N = 0 := by sorry
