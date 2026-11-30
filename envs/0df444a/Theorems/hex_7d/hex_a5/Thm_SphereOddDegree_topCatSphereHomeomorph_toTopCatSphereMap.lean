-- Prove2me | Theorems.hex_7d.hex_a5.Thm_SphereOddDegree_topCatSphereHomeomorph_toTopCatSphereMap
-- name    : SphereOddDegree.topCatSphereHomeomorph_toTopCatSphereMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:18.53989+00:00
-- url     : https://prove2.me/theorems/7da51d2e-dc67-45b8-a23f-4bbd32bc5e84
-- title:
--   Sphere Odd Degree: top Cat Sphere Homeomorph to Top Cat Sphere Map
-- statement:
--   Naturality of the transport with respect to the homeomorphism bridge: the
--   transported morphism is conjugate to `f` through `topCatSphereHomeomorph`.
--   This is the compatibility lemma a (co)homology functor consumes when comparing
--   the induced map of `toTopCatSphereMap f` with that of `f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L134-L137
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L134-L137

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphereHomeomorph_toTopCatSphereMap {n m : ℕ} (f : C(Sphere n, Sphere m))
    (x : (TopCat.sphere.{0} n : Type)) :
    topCatSphereHomeomorph m ((toTopCatSphereMap f) x)
      = f (topCatSphereHomeomorph n x) := by sorry
