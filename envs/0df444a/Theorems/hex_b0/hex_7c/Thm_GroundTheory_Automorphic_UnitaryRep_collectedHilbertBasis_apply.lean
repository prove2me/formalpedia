-- Prove2me | Theorems.hex_b0.hex_7c.Thm_GroundTheory_Automorphic_UnitaryRep_collectedHilbertBasis_apply
-- name    : GroundTheory.Automorphic.UnitaryRep.collectedHilbertBasis_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:56:53.97265+00:00
-- url     : https://prove2.me/theorems/b07c1951-41ca-408b-bb17-779fdd86df20
-- title:
--   Unitary Rep: collected Hilbert Basis apply
-- statement:
--   The Unitary Rep construction uses the collected Hilbert Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaSpectral.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaSpectral.lean#L151-L154

import Mathlib
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_75.hex_47.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations
import Definitions.hex_bd.hex_3f.Def_GroundTheory_AutomorphicForms_TraceFormulaSpectral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace InnerProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable (π : UnitaryRep G H) (μ : Measure G) (f : G →₁[μ] ℂ)
variable {J : Type*} {V : J → Submodule ℂ H} [∀ j, CompleteSpace (V j)]
  (hinv : ∀ j, π.IsInvariant (V j))
variable {π μ f}
variable (hsum : IsHilbertSum ℂ (fun j => V j) fun j => (V j).subtypeₗᵢ)

theorem GroundTheory.Automorphic.UnitaryRep.collectedHilbertBasis_apply (a : Σ j, (exists_hilbertBasis ℂ (V j)).choose) :
    collectedHilbertBasis hsum a = ((stdHilbertBasis ℂ (V a.1) a.2 : V a.1) : H) := by sorry
