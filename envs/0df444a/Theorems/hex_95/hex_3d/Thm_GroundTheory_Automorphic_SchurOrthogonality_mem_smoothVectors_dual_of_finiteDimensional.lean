-- Prove2me | Theorems.hex_95.hex_3d.Thm_GroundTheory_Automorphic_SchurOrthogonality_mem_smoothVectors_dual_of_finiteDimensional
-- name    : GroundTheory.Automorphic.SchurOrthogonality.mem_smoothVectors_dual_of_finiteDimensional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:49.738304+00:00
-- url     : https://prove2.me/theorems/953d89b3-186c-514c-b9f7-0c1f97b65f33
-- title:
--   Schur Orthogonality: mem smooth Vectors dual of finite Dimensional
-- statement:
--   The Schur Orthogonality construction uses the mem smooth Vectors dual of finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L35-L50

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}

theorem GroundTheory.Automorphic.SchurOrthogonality.mem_smoothVectors_dual_of_finiteDimensional [FiniteDimensional ℂ V] (hπs : IsSmooth π)
    (φ : Module.Dual ℂ V) : φ ∈ smoothVectors (Representation.dual π) := by sorry
