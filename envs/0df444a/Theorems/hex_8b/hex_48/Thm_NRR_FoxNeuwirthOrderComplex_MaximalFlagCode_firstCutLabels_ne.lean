-- Prove2me | Theorems.hex_8b.hex_48.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_firstCutLabels_ne
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.firstCutLabels_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:54.345083+00:00
-- url     : https://prove2.me/theorems/8b48995d-c9b1-58ea-bb94-e374240a119a
-- title:
--   Maximal Flag Code: first Cut Labels ne
-- statement:
--   The two labels around the first removed bar are distinct.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L82-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L82-L88

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.firstCutLabels_ne
    (hp : Nat.Prime p) (z : Code p) :
    firstCutLeftLabel hp z ≠ firstCutRightLabel hp z := by sorry
