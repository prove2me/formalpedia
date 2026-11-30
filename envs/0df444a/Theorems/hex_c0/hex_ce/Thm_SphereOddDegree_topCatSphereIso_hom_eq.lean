-- Prove2me | Theorems.hex_c0.hex_ce.Thm_SphereOddDegree_topCatSphereIso_hom_eq
-- name    : SphereOddDegree.topCatSphereIso_hom_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:46:47.608539+00:00
-- url     : https://prove2.me/theorems/c0ce387b-f646-4d3e-bfe2-23555481400e
-- title:
--   Sphere Odd Degree: top Cat Sphere Iso hom eq
-- statement:
--   The `hom` of `topCatSphereIso` is `TopCat.ofHom` of the bundled homeomorphism
--   (viewed as a continuous map). This identifies the categorical isomorphism with
--   the homeomorphism at the level of `TopCat` morphisms.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L76-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L76-L80

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphereIso_hom_eq {n : ℕ} :
    (topCatSphereIso n).hom
      = TopCat.ofHom (X := TopCat.sphere.{0} n) (Y := TopCat.of (Sphere n))
          (topCatSphereHomeomorph n : C((TopCat.sphere.{0} n : Type), Sphere n)) := by sorry
