-- Prove2me | Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
-- name    : SphereOddDegree.toTopCatSphereMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:39.314803+00:00
-- url     : https://prove2.me/theorems/c1af2405-56ef-41f8-9d0d-e5c139bdd678
-- title:
--   Sphere Odd Degree: to Top Cat Sphere Map apply
-- statement:
--   The transported morphism evaluates as `f` on the underlying points (modulo
--   the `ULift` wrapper): it sends `ULift.up x ↦ ULift.up (f x)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L111-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L111-L113

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.toTopCatSphereMap_apply {n m : ℕ} (f : C(Sphere n, Sphere m))
    (x : (TopCat.sphere.{0} n : Type)) :
    (toTopCatSphereMap f) x = ULift.up (f x.down) := by sorry

attribute [defeq] SphereOddDegree.toTopCatSphereMap_apply
