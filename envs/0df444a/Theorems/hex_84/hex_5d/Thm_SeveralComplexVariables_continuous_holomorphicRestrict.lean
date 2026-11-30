-- Prove2me | Theorems.hex_84.hex_5d.Thm_SeveralComplexVariables_continuous_holomorphicRestrict
-- name    : SeveralComplexVariables.continuous_holomorphicRestrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:40.272862+00:00
-- url     : https://prove2.me/theorems/845dd6f3-127d-5ca3-bf63-c5df451fd8a1
-- title:
--   Several Complex Variables: continuous holomorphic Restrict
-- statement:
--   Restriction is continuous for the compact-open topology.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L160-L165
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L160-L165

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

theorem SeveralComplexVariables.continuous_holomorphicRestrict {U V : TopologicalSpace.Opens (ι → ℂ)}
    (hVU : V ≤ U) : Continuous (holomorphicRestrict (F := F) hVU) := by sorry
