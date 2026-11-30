-- Prove2me | Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
-- name    : SphereOddDegree.cochainCast_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:36:55.221457+00:00
-- url     : https://prove2.me/theorems/82ae0c84-0ead-592b-9a9d-e5242cec1a30
-- title:
--   Sphere Odd Degree: cochain Cast cast
-- statement:
--   The degree cast along `h` followed by the cast along `h.symm` is the identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L65-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L65-L69

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCast_cast {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') (φ : singularCochainGroup R Z m) :
    cochainCast h.symm (cochainCast h φ) = φ := by sorry
