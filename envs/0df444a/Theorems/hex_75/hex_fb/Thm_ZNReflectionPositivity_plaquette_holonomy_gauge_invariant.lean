-- Prove2me | Theorems.hex_75.hex_fb.Thm_ZNReflectionPositivity_plaquette_holonomy_gauge_invariant
-- name    : ZNReflectionPositivity.plaquette_holonomy_gauge_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:18:53.160071+00:00
-- url     : https://prove2.me/theorems/75fba243-a9bf-565f-bcd3-b29b1ec47d00
-- title:
--   Plaquette holonomy gauge invariant: Theorem 4 (Exact Temporal-Gauge Plaquette Holonomy Preservation mod N):
-- statement:
--   Theorem 4 (Exact Temporal-Gauge Plaquette Holonomy Preservation mod N):
--       Under a Z_N vertex gauge transformation u(e) -> u(e) + lam(src) - lam(dst) (mod N),
--       every 4-edge plaquette holonomy (u1 + u2 - u3 - u4) mod N is strictly invariant,
--       and choosing lam_minus = lam_plus + u_perp gauges every crossing temporal link to 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.plaquette_holonomy_gauge_invariant` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L186-L193

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.plaquette_holonomy_gauge_invariant (N : Int) (u1 u2 u3 u4 l1 l2 l3 l4 : Int) :
    ((u1 + l1 - l2) + (u2 + l2 - l3) - (u3 + l4 - l3) - (u4 + l1 - l4)) % N =
      (u1 + u2 - u3 - u4) % N := by sorry
