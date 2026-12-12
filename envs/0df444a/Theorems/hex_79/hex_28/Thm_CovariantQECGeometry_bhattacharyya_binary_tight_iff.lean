-- Prove2me | Theorems.hex_79.hex_28.Thm_CovariantQECGeometry_bhattacharyya_binary_tight_iff
-- name    : CovariantQECGeometry.bhattacharyya_binary_tight_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:57.806469+00:00
-- url     : https://prove2.me/theorems/79289ce6-98c0-5f9e-b2c2-bc706424d01f
-- title:
--   Bhattacharyya binary tight iff: 2. Exact equality characterization of the binary Bhattacharyya bound:
-- statement:
--   2. Exact equality characterization of the binary Bhattacharyya bound:
--       tightness holds iff u = v or u + v = d (i.e., u/d = v/d or u/d + v/d = 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.bhattacharyya_binary_tight_iff` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L133-L153

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.bhattacharyya_binary_tight_iff (u v d : Int) :
    (d * d - (v - u) * (v - u) - ((d - u) * (d - v) + u * v)) ^ 2
      = 4 * ((d - u) * (d - v)) * (u * v)
    ↔ (u = v ∨ u + v = d) := by sorry
