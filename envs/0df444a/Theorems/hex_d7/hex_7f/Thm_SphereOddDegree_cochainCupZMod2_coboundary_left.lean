-- Prove2me | Theorems.hex_d7.hex_7f.Thm_SphereOddDegree_cochainCupZMod2_coboundary_left
-- name    : SphereOddDegree.cochainCupZMod2_coboundary_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:06:28.053258+00:00
-- url     : https://prove2.me/theorems/d77fadae-cc4f-5a2e-a1d2-deeb10ed054a
-- title:
--   Sphere Odd Degree: cochain Cup ZMod2 coboundary left
-- statement:
--   **Coboundary of a cup, right factor a cocycle.** If `δψ = 0` then
--   `δ(η ⌣ ψ) = cast (δη ⌣ ψ)`. Equivalently, the cup of the coboundary `δη` with the
--   cocycle `ψ` is itself a coboundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L121-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L121-L127

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCupZMod2_coboundary_left {X : TopCat.{0}} (p q : ℕ)
    (η : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q η ψ)
      = cochainCast (aw_degree_left_succ p q)
          (cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p η) ψ) := by sorry
