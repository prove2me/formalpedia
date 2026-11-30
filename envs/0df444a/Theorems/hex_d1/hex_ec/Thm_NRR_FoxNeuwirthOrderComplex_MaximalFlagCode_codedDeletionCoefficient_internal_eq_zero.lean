-- Prove2me | Theorems.hex_d1.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_codedDeletionCoefficient_internal_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedDeletionCoefficient_internal_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:22.814038+00:00
-- url     : https://prove2.me/theorems/d1ecf028-99fe-5c21-8649-891a997a3186
-- title:
--   Maximal Flag Code: coded Deletion Coefficient internal eq zero
-- statement:
--   Every nonterminal code-indexed deleted-position sum vanishes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L139-L157
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L139-L157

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedDeletionCoefficient_internal_eq_zero
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2))
    (k : Fin ((p - 2) + 2))
    (hk : k.1 < p - 1) :
    codedDeletionCoefficient hp target k = 0 := by sorry
