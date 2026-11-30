-- Prove2me | Theorems.hex_ad.hex_e3.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_bottomPartner_ne
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:11.691009+00:00
-- url     : https://prove2.me/theorems/ade31e62-f50e-54a3-82af-c8f17b4a9588
-- title:
--   Maximal Flag Code: bottom Partner ne
-- statement:
--   Bottom pairing has no fixed points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L149-L157
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L149-L157

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_ne (hp : Nat.Prime p) (z : Code p) :
    bottomPartner hp z ≠ z := by sorry
