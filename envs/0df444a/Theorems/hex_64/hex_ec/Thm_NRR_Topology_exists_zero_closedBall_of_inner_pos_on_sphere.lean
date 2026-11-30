-- Prove2me | Theorems.hex_64.hex_ec.Thm_NRR_Topology_exists_zero_closedBall_of_inner_pos_on_sphere
-- name    : NRR.Topology.exists_zero_closedBall_of_inner_pos_on_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:23:02.698134+00:00
-- url     : https://prove2.me/theorems/64ec9d92-f19e-5c4a-a0b4-dfa07ce0038b
-- title:
--   Topology: exists zero closed Ball of inner pos on sphere
-- statement:
--   A continuous vector field that is strictly outward on the unit sphere has a zero
--   in the closed unit ball.  The positive-dimensional assumption is exactly what is
--   needed by the integral sphere-degree API.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Topology/OutwardFieldZero.lean#L60-L148
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Topology/OutwardFieldZero.lean#L60-L148

import Mathlib
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Definitions.hex_94.hex_15.Def_NRR_Topology_OutwardFieldZero
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
noncomputable section
open Metric RealInnerProductSpace
open NRR
open NRR.Topology
open SphereOddDegree
variable {d : Nat}

theorem NRR.Topology.exists_zero_closedBall_of_inner_pos_on_sphere
    (hd : 1 ≤ d)
    (F : Ambient d → Ambient d)
    (hF : Continuous F)
    (hout : ∀ x : Ambient d, ‖x‖ = 1 → 0 < inner Real x (F x)) :
    ∃ x : Ambient d, x ∈ closedBall 0 1 ∧ F x = 0 := by sorry
