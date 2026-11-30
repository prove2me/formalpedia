-- Prove2me | Theorems.hex_c0.hex_47.Thm_SphereOddDegree_rpAlpha_kroneckerMap
-- name    : SphereOddDegree.rpAlpha_kroneckerMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:37.184133+00:00
-- url     : https://prove2.me/theorems/c0474a2c-8eb6-5ceb-9522-23ec4d487b52
-- title:
--   Sphere Odd Degree: rp Alpha kronecker Map
-- statement:
--   The defining property of `rpAlpha`: its Kronecker functional is the monodromy
--   functional `m.g`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L82-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L82-L84

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.rpAlpha_kroneckerMap (n : ℕ) (m : MonodromyFunctional n) :
    (kroneckerMap (TopCat.of (RP n)) 1).hom (rpAlpha n m) = m.g := by sorry
