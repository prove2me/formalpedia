-- Prove2me | Theorems.hex_8d.hex_d6.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_transport_chain_apply
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.transport_chain_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:20.720108+00:00
-- url     : https://prove2.me/theorems/8dd66fd1-33e5-5f47-a254-a0fe99efe136
-- title:
--   Maximal Flag Code: transport chain apply
-- statement:
--   Transporting a chain along a dimension equality and evaluating it on the correspondingly
--   transported simplex recovers the original evaluation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L174-L177
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L174-L177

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.transport_chain_apply {a b : ℕ} (h : a = b) (f : Simplex p a → ZMod p)
    (s : Simplex p a) :
    (h ▸ f) (Equiv.cast (congrArg (Simplex p) h) s) = f s := by sorry
