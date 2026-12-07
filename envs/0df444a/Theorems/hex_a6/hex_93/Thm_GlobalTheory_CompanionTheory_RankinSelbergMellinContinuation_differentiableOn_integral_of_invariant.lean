-- Prove2me | Theorems.hex_a6.hex_93.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_differentiableOn_integral_of_invariant
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.differentiableOn_integral_of_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:58.009783+00:00
-- url     : https://prove2.me/theorems/a693db4a-7cf8-53d3-ae8b-9dcda9c109a6
-- title:
--   Rankin Selberg Mellin Continuation: differentiable On integral of invariant
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the differentiable On integral of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L24-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L24-L64

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.differentiableOn_integral_of_invariant {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (m : Measure K)
    [IsFiniteMeasure m] (U : Subgroup K) (hU : IsOpen (U : Set K)) (G : ℂ → K → ℂ) (D : Set ℂ)
    (hinv : ∀ s κ, ∀ u ∈ U, G s (κ * u) = G s κ)
    (hd : ∀ κ, DifferentiableOn ℂ (fun s => G s κ) D) :
    DifferentiableOn ℂ (fun s => ∫ κ, G s κ ∂m) D := by sorry
