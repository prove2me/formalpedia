-- Prove2me | Theorems.hex_5f.hex_5b.Thm_GroundTheory_Automorphic_t2Space_unitaryPoints
-- name    : GroundTheory.Automorphic.t2Space_unitaryPoints
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T23:36:09.834599+00:00
-- url     : https://prove2.me/theorems/5f5ba24c-c0d4-4106-b129-535f91094558
-- title:
--   Automorphic: t2 Space unitary Points
-- statement:
--   The Automorphic construction uses the t2 Space unitary Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicUnitaryGroups/Topology.lean#L288-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicUnitaryGroups/Topology.lean#L288-L290

import Mathlib
import Definitions.hex_84.hex_41.Def_GroundTheory_AutomorphicForms_UnitaryGroupEquations
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology
noncomputable section
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local instance] tensorTopology finite_of_isQuadraticExtension
variable (H : Matrix ι ι E)
variable (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] isModuleTopology_tensor
attribute [local instance] isTopologicalRing_tensor
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable {H R}
variable (H R)

theorem GroundTheory.Automorphic.t2Space_unitaryPoints (hH : IsUnit H.det) [T2Space R] :
    T2Space (unitaryPoints K E H R) := by sorry
