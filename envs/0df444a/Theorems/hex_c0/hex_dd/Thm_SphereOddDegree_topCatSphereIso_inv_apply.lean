-- Prove2me | Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
-- name    : SphereOddDegree.topCatSphereIso_inv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:39.012402+00:00
-- url     : https://prove2.me/theorems/c0ddbb13-7576-43b9-8a6a-e33cca13c366
-- title:
--   Sphere Odd Degree: top Cat Sphere Iso inv apply
-- statement:
--   The `inv` component of `topCatSphereIso` acts by `ULift.up`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L70-L71
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L70-L71

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphereIso_inv_apply {n : ℕ} (y : Sphere n) :
    (topCatSphereIso n).inv y = (ULift.up y : (TopCat.sphere.{0} n : Type)) := by sorry

attribute [defeq] SphereOddDegree.topCatSphereIso_inv_apply
