-- Prove2me | Theorems.hex_c8.hex_4c.Thm_SphereOddDegree_cochainCupZMod2_coboundary_right
-- name    : SphereOddDegree.cochainCupZMod2_coboundary_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:02:24.479126+00:00
-- url     : https://prove2.me/theorems/c84c3070-1f80-54a4-82c6-5a78dd838b7e
-- title:
--   Sphere Odd Degree: cochain Cup ZMod2 coboundary right
-- statement:
--   **Coboundary of a cup, left factor a cocycle.** If `δa = 0` then
--   `δ(a ⌣ ψ) = cast (a ⌣ δψ)`. Equivalently, the cup of the cocycle `a` with the
--   coboundary `δψ` is itself a coboundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L110-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L110-L116

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCupZMod2_coboundary_right {X : TopCat.{0}} (p q : ℕ)
    (a : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (ha : cochainCoboundary (ZMod 2) X p a = 0) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q a ψ)
      = cochainCast (aw_degree_right_succ p q)
          (cochainCup p (q + 1) a (cochainCoboundary (ZMod 2) X q ψ)) := by sorry
