-- Prove2me | Theorems.hex_c9.hex_09.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_eQ_castSucc_ne_succ
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.eQ_castSucc_ne_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:16.832562+00:00
-- url     : https://prove2.me/theorems/c909de14-7428-5ee2-8129-a50443cfa5ce
-- title:
--   Maximal Flag Code: e Q cast Succ ne succ
-- statement:
--   The two removal steps around an internal position are distinct after reindexing.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L197-L199
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L197-L199

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.eQ_castSucc_ne_succ (hp : Nat.Prime p) (i : Fin (p - 2)) :
    eQ hp i.castSucc ≠ eQ hp i.succ := by sorry
