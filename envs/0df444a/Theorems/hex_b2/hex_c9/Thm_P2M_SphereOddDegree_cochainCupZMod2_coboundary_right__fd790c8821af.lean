-- Prove2me | Theorems.hex_b2.hex_c9.Thm_P2M_SphereOddDegree_cochainCupZMod2_coboundary_right__fd790c8821af
-- name    : P2M_SphereOddDegree_cochainCupZMod2_coboundary_right__fd790c8821af
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:19.479685+00:00
-- url     : https://prove2.me/theorems/b2c96825-0f2a-412a-90db-a5b8f394d363
-- title:
--   P2 M Sphere Odd Degree cochain Cup ZMod2 coboundary right  fd790c8821af: P2 M Sphere Odd Degree cochain Cup ZMod2 coboundary right  fd790c8821af
-- statement:
--   **`a ⌣ δη` is a coboundary (explicit form).** When `a` is a cocycle,
--   `a ⌣ δη` equals the degree-relabelled coboundary `cast (δ(a ⌣ η))`, exhibiting it
--   explicitly as a coboundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L143-L149
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L143-L149

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem P2M_SphereOddDegree_cochainCupZMod2_coboundary_right__fd790c8821af {X : TopCat.{0}} (p q : ℕ)
    (a : singularCochainGroup (ZMod 2) X p) (η : singularCochainGroup (ZMod 2) X q)
    (ha : cochainCoboundary (ZMod 2) X p a = 0) :
    cochainCup p (q + 1) a (cochainCoboundary (ZMod 2) X q η)
      = cochainCast (aw_degree_right_succ p q).symm
          (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q a η)) := by sorry

alias «SphereOddDegree».«cochainCupZMod2_coboundary_right'» := P2M_SphereOddDegree_cochainCupZMod2_coboundary_right__fd790c8821af
