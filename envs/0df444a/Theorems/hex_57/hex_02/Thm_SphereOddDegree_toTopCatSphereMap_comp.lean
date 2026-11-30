-- Prove2me | Theorems.hex_57.hex_02.Thm_SphereOddDegree_toTopCatSphereMap_comp
-- name    : SphereOddDegree.toTopCatSphereMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:51.1364+00:00
-- url     : https://prove2.me/theorems/57023d4c-b605-425a-86f4-60970626f9ae
-- title:
--   Sphere Odd Degree: to Top Cat Sphere Map comp
-- statement:
--   The transport is functorial: it turns composition of continuous maps into
--   composition of `TopCat` morphisms (in the same order).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L123-L128
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L123-L128

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.toTopCatSphereMap_comp {n m k : ℕ} (f : C(Sphere n, Sphere m))
    (g : C(Sphere m, Sphere k)) :
    toTopCatSphereMap (g.comp f)
      = toTopCatSphereMap f ≫ toTopCatSphereMap g := by sorry
