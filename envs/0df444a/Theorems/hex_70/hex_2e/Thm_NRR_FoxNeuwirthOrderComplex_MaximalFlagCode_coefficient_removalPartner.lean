-- Prove2me | Theorems.hex_70.hex_2e.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_coefficient_removalPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.coefficient_removalPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:41.751833+00:00
-- url     : https://prove2.me/theorems/702efd5c-9285-5604-93d6-57dfca110a1b
-- title:
--   Maximal Flag Code: coefficient removal Partner
-- statement:
--   Removal-step pairing reverses the code orientation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L225-L230
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L225-L230

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.coefficient_removalPartner
    (hp : Nat.Prime p) (i : Fin (p - 2)) (z : Code p) :
    coefficient (removalPartner hp i z) = - coefficient z := by sorry
