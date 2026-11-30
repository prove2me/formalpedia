-- Prove2me | Theorems.hex_cc.hex_3f.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_coefficient_bottomPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.coefficient_bottomPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:16.987717+00:00
-- url     : https://prove2.me/theorems/cc3fe540-94aa-5871-bbb7-87c39d8f5278
-- title:
--   Maximal Flag Code: coefficient bottom Partner
-- statement:
--   Bottom pairing reverses the code orientation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L170-L175
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L170-L175

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.coefficient_bottomPartner
    (hp : Nat.Prime p) (z : Code p) :
    coefficient (bottomPartner hp z) = - coefficient z := by sorry
