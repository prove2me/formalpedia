-- Prove2me | Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
-- name    : SphereOddDegree.topCatSphereIso_hom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:46.077407+00:00
-- url     : https://prove2.me/theorems/94489bfa-5074-4e78-b0b6-451f8ad47210
-- title:
--   Sphere Odd Degree: top Cat Sphere Iso hom apply
-- statement:
--   The `hom` component of `topCatSphereIso` acts by `ULift.down`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L65-L66
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L65-L66

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphereIso_hom_apply {n : ℕ} (x : (TopCat.sphere.{0} n : Type)) :
    (topCatSphereIso n).hom x = x.down := by sorry

attribute [defeq] SphereOddDegree.topCatSphereIso_hom_apply
