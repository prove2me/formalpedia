-- Prove2me | Theorems.hex_d9.hex_d4.Thm_GroundTheory_Automorphic_SchurOrthogonality_isAdmissible_of_finiteDimensional
-- name    : GroundTheory.Automorphic.SchurOrthogonality.isAdmissible_of_finiteDimensional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:50.693458+00:00
-- url     : https://prove2.me/theorems/d9d4fdd1-66fe-58ee-a053-866909d164d6
-- title:
--   Schur Orthogonality: is Admissible of finite Dimensional
-- statement:
--   The Schur Orthogonality construction uses the is Admissible of finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L85-L87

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
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]

theorem GroundTheory.Automorphic.SchurOrthogonality.isAdmissible_of_finiteDimensional [FiniteDimensional ℂ V] (hπs : IsSmooth π) :
    IsAdmissible π := by sorry
