-- Prove2me | Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
-- name    : SphereOddDegree.topCatSphereHomeomorph_symm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:39.908354+00:00
-- url     : https://prove2.me/theorems/a21687f9-9c7f-48d7-b5b9-0aca4c7b6ec4
-- title:
--   Sphere Odd Degree: top Cat Sphere Homeomorph symm apply
-- statement:
--   The inverse homeomorphism `Sphere n → TopCat.sphere n` is `ULift.up`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L59-L61
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L59-L61

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphereHomeomorph_symm_apply {n : ℕ} (y : Sphere n) :
    (topCatSphereHomeomorph n).symm y = (ULift.up y : (TopCat.sphere.{u} n : Type u)) := by sorry

attribute [defeq] SphereOddDegree.topCatSphereHomeomorph_symm_apply
