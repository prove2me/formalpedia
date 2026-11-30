-- Prove2me | Theorems.hex_77.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_smallSectionCount_mono_7b2136de5bda
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_smallSectionCount_mono_7b2136de5bda
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:41.91913+00:00
-- url     : https://prove2.me/theorems/7714e313-df3d-53e7-8330-5c3e62265e6a
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Sections small Section Count mono 7b2136de5bda: P2 M Ground Theory Heights  Heights Targets Lift Block Sections small Section Count mono 7b2136de
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Sections small Section Count mono 7b2136de5bda construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Sections small Section Count mono 7b2136de5bda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L219-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L219-L231

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_smallSectionCount_mono_7b2136de5bda {P P' : ℕ → Ω → Prop} {La La' : ℕ → AddSubgroup Ω} {τ τ' : ℕ}
    (h : ∀ s ∈ La τ, P τ s → s ∈ La' τ' ∧ P' τ' s) (hfin : {s : La' τ' | P' τ' (s : Ω)}.Finite) :
    smallSectionCount P La τ ≤ smallSectionCount P' La' τ' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockSections».«smallSectionCount_mono» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_smallSectionCount_mono_7b2136de5bda
