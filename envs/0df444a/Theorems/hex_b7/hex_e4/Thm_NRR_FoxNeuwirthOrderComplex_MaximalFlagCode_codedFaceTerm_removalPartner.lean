-- Prove2me | Theorems.hex_b7.hex_e4.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_codedFaceTerm_removalPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedFaceTerm_removalPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:48.351348+00:00
-- url     : https://prove2.me/theorems/b7e40707-64d1-5393-acb6-c8c4d77c206f
-- title:
--   Maximal Flag Code: coded Face Term removal Partner
-- statement:
--   A removal partner negates the complete positive-internal-face summand.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L101-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L101-L122

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedFaceTerm_removalPartner
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2))
    (i : Fin (p - 2))
    (z : Code p) :
    codedFaceTerm hp target i.succ.castSucc (removalPartner hp i z) =
      - codedFaceTerm hp target i.succ.castSucc z := by sorry
