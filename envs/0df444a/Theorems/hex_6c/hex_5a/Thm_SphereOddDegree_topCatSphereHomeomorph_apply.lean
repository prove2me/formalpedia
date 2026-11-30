-- Prove2me | Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
-- name    : SphereOddDegree.topCatSphereHomeomorph_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:04:31.043336+00:00
-- url     : https://prove2.me/theorems/6c5a4fdd-1b2f-4818-90d2-bcbe7a8bef94
-- title:
--   Sphere Odd Degree: top Cat Sphere Homeomorph apply
-- statement:
--   The forward homeomorphism `TopCat.sphere n → Sphere n` is `ULift.down`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L54-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L54-L55

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphereHomeomorph_apply {n : ℕ} (x : (TopCat.sphere.{u} n : Type u)) :
    topCatSphereHomeomorph n x = x.down := by sorry

attribute [defeq] SphereOddDegree.topCatSphereHomeomorph_apply
