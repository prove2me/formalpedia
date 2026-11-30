-- Prove2me | Theorems.hex_a8.hex_0c.Thm_SeveralComplexVariables_continuous_holomorphicMap_eval
-- name    : SeveralComplexVariables.continuous_holomorphicMap_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:41.244606+00:00
-- url     : https://prove2.me/theorems/a80c7d72-1103-434d-9bb0-9955cdb6d674
-- title:
--   Several Complex Variables: continuous holomorphic Map eval
-- statement:
--   Evaluation at a point is continuous in the compact-open topology.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L108-L110
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L108-L110

module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [CompleteSpace F]

theorem SeveralComplexVariables.continuous_holomorphicMap_eval (U : TopologicalSpace.Opens (ι → ℂ)) (z : U) :
    Continuous (fun f : HolomorphicMap U F => f.val z) := by sorry
