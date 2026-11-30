-- Prove2me | Theorems.hex_8e.hex_9d.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_bottomPartner_involutive
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:56.820302+00:00
-- url     : https://prove2.me/theorems/8e9d4116-2a95-5b28-ad7f-1bafe5953b03
-- title:
--   Maximal Flag Code: bottom Partner involutive
-- statement:
--   Bottom pairing is an involution.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L132-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L132-L146

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_involutive (hp : Nat.Prime p) :
    Function.Involutive (bottomPartner hp : Code p → Code p) := by sorry
