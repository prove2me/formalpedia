-- Prove2me | Theorems.hex_49.hex_88.Thm_ZNReflectionPositivity_fibered_site_reflection_pos
-- name    : ZNReflectionPositivity.fibered_site_reflection_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:20:24.473686+00:00
-- url     : https://prove2.me/theorems/498806df-215e-5737-bff1-4245d6f5e81f
-- title:
--   Fibered site reflection pos: Theorem 3 (Fibered Site-Reflection Positivity):
-- statement:
--   Theorem 3 (Fibered Site-Reflection Positivity):
--       For any positive slice weights w0(u0) >= 0 and half-space weights wp(u+, u0),
--       the fibered reflection pairing sum_{u0} w0(u0) (sum_{u+} wp(u+,u0) F(u+,u0))^2 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.fibered_site_reflection_pos` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L164-L182

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.fibered_site_reflection_pos (n0 np : Nat)
    (w0 : Fin n0 → Int) (wp : Fin np → Fin n0 → Int) (F : Fin np → Fin n0 → Int)
    (hw0 : ∀ u0, 0 ≤ w0 u0) :
    0 ≤ sumFin n0 (fun u0 =>
          w0 u0 * quadForm np (fun x y => wp x u0 * wp y u0) (fun x => F x u0)) := by sorry
