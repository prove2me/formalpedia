-- Prove2me | Theorems.hex_65.hex_0e.Thm_GlobalTheory_CuspSpectrum_isDiscreteSum_of_repOp
-- name    : GlobalTheory.CuspSpectrum.isDiscreteSum_of_repOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:35:39.499648+00:00
-- url     : https://prove2.me/theorems/650e01af-3097-5e55-b975-0711c9330b22
-- title:
--   Cusp Spectrum: is Discrete Sum of rep Op
-- statement:
--   The Cusp Spectrum construction uses the is Discrete Sum of rep Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/CuspDiscreteDecompositionOfTraceClass.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/CuspDiscreteDecompositionOfTraceClass.lean#L34-L40

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.Orb GlobalTheory.AdelicU GlobalTheory.SplitWeil
open scoped Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.CuspSpectrum

theorem GlobalTheory.CuspSpectrum.isDiscreteSum_of_repOp {G K : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ρ : G →* (K →L[ℂ] K)} (hρ : IsUnitaryRep ρ)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (h : ∀ v ≠ 0, ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      IsCompactOperator (repOp ρ μ f) ∧ repOp ρ μ f v ≠ 0) : IsDiscreteSum ρ := by sorry
