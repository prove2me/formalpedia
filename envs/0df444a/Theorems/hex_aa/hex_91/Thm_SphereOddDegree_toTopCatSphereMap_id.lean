-- Prove2me | Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
-- name    : SphereOddDegree.toTopCatSphereMap_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:50:17.036544+00:00
-- url     : https://prove2.me/theorems/aa9148d7-943c-4b94-a872-ac51acdc4566
-- title:
--   Sphere Odd Degree: to Top Cat Sphere Map id
-- statement:
--   The transport sends the identity continuous map to the identity morphism.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L117-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L117-L119

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.toTopCatSphereMap_id (n : ℕ) :
    toTopCatSphereMap (ContinuousMap.id (Sphere n)) = 𝟙 _ := by sorry
