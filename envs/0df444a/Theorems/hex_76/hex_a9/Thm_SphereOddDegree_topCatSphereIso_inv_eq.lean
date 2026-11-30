-- Prove2me | Theorems.hex_76.hex_a9.Thm_SphereOddDegree_topCatSphereIso_inv_eq
-- name    : SphereOddDegree.topCatSphereIso_inv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:08.346585+00:00
-- url     : https://prove2.me/theorems/76a92e5e-9551-42c6-9fae-8b20ac4263e0
-- title:
--   Sphere Odd Degree: top Cat Sphere Iso inv eq
-- statement:
--   The `inv` of `topCatSphereIso` is `TopCat.ofHom` of the inverse homeomorphism
--   (viewed as a continuous map).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L84-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L84-L88

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphereIso_inv_eq {n : ℕ} :
    (topCatSphereIso n).inv
      = TopCat.ofHom (X := TopCat.of (Sphere n)) (Y := TopCat.sphere.{0} n)
          ((topCatSphereHomeomorph n).symm : C(Sphere n, (TopCat.sphere.{0} n : Type))) := by sorry
