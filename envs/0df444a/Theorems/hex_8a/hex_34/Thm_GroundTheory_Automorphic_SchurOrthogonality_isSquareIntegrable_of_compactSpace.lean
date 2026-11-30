-- Prove2me | Theorems.hex_8a.hex_34.Thm_GroundTheory_Automorphic_SchurOrthogonality_isSquareIntegrable_of_compactSpace
-- name    : GroundTheory.Automorphic.SchurOrthogonality.isSquareIntegrable_of_compactSpace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:56.245206+00:00
-- url     : https://prove2.me/theorems/8a344d75-5b03-5c40-a70d-52c3bb27da90
-- title:
--   Schur Orthogonality: is Square Integrable of compact Space
-- statement:
--   The Schur Orthogonality construction uses the is Square Integrable of compact Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L91-L99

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
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}

theorem GroundTheory.Automorphic.SchurOrthogonality.isSquareIntegrable_of_compactSpace [CompactSpace (G ⧸ Z)] [IsFiniteMeasure ν]
    (hπs : IsSmooth π) (h1 : ∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v) :
    IsSquareIntegrable Z ν π := by sorry
