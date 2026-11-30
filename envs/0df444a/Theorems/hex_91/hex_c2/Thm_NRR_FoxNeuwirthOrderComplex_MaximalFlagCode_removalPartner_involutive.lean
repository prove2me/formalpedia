-- Prove2me | Theorems.hex_91.hex_c2.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_removalPartner_involutive
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.removalPartner_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:40.06692+00:00
-- url     : https://prove2.me/theorems/91c25107-324f-5798-a0f2-6aaaec45e964
-- title:
--   Maximal Flag Code: removal Partner involutive
-- statement:
--   Removal-step pairing is an involution.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L202-L211
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L202-L211

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.removalPartner_involutive
    (hp : Nat.Prime p) (i : Fin (p - 2)) :
    Function.Involutive (removalPartner hp i : Code p → Code p) := by sorry
