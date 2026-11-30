-- Prove2me | Theorems.hex_5d.hex_22.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_val_succAbove_eq
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.val_succAbove_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:54.289554+00:00
-- url     : https://prove2.me/theorems/5d22b1ab-c3d5-5002-8909-7909be6b21f7
-- title:
--   Maximal Flag Code: val succ Above eq
-- statement:
--   The value of `Fin.succAbove` as an explicit `if`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L185-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L185-L193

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.val_succAbove_eq {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    (k.succAbove j).1 = if j.1 < k.1 then j.1 else j.1 + 1 := by sorry
