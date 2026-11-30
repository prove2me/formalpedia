-- Prove2me | Theorems.hex_4e.hex_b2.Thm_SphereOddDegree_cochainCast_add
-- name    : SphereOddDegree.cochainCast_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:04.673134+00:00
-- url     : https://prove2.me/theorems/4eb23c37-cfa5-524d-a72f-8f31ae46a81c
-- title:
--   Sphere Odd Degree: cochain Cast add
-- statement:
--   The degree cast is additive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L59-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L59-L62

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCast_add {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ} (h : m = m')
    (φ ψ : singularCochainGroup R Z m) :
    cochainCast h (φ + ψ) = cochainCast h φ + cochainCast h ψ := by sorry
