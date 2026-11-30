-- Prove2me | Theorems.hex_ac.hex_65.Thm_SphereOddDegree_cochainCupZMod2_respects_cocycles
-- name    : SphereOddDegree.cochainCupZMod2_respects_cocycles
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:36:54.425562+00:00
-- url     : https://prove2.me/theorems/ac657a44-cb29-537e-bb8a-87db6f3d2b38
-- title:
--   Sphere Odd Degree: cochain Cup ZMod2 respects cocycles
-- statement:
--   **The cup of two cocycles is a cocycle.** If `δφ = 0` and `δψ = 0` then
--   `δ(φ ⌣ ψ) = 0`. This is what makes the cup product defined on cocycle
--   representatives.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L97-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L97-L103

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCupZMod2_respects_cocycles {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ ψ) = 0 := by sorry
