-- Prove2me | Theorems.hex_4b.hex_d2.Thm_ZNReflectionPositivity_chebyshev_sum_identity
-- name    : ZNReflectionPositivity.chebyshev_sum_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:20:07.001073+00:00
-- url     : https://prove2.me/theorems/4bd2dce8-c445-5164-8590-069a074b9583
-- title:
--   Chebyshev sum identity (ARR-2026-10JJK0VCCS87VTQH)
-- statement:
--   Formalized theorem `ZNReflectionPositivity.chebyshev_sum_identity` from **A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance** (`ARR-2026-10JJK0VCCS87VTQH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L251-L266

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.chebyshev_sum_identity (N : Nat) (w c : Fin N → Int) :
    2 * ((N : Int) * sumFin N (fun k => w k * c k) - sumFin N w * sumFin N c) =
      sumFin N (fun j => sumFin N (fun k => (w j - w k) * (c j - c k))) := by sorry
