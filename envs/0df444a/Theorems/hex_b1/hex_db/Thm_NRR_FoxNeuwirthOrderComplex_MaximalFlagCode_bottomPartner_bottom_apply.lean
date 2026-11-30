-- Prove2me | Theorems.hex_b1.hex_db.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_bottomPartner_bottom_apply
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_bottom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:16.949503+00:00
-- url     : https://prove2.me/theorems/b1db2584-5d27-5396-8e8b-448ccd9b0cb0
-- title:
--   Maximal Flag Code: bottom Partner bottom apply
-- statement:
--   The bottom pairing swaps the ranks of the two labels and fixes every other rank.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L109-L114
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L109-L114

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_bottom_apply
    (hp : Nat.Prime p) (z : Code p) (i : Fin p) :
    (bottomPartner hp z).bottom i =
      z.bottom ((Equiv.swap (firstCutLeftLabel hp z)
        (firstCutRightLabel hp z)) i) := by sorry
