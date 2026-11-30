-- Prove2me | Theorems.hex_85.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_limit_of_data
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.limit_of_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:53:30.806445+00:00
-- url     : https://prove2.me/theorems/851a0b09-fb96-56c0-ad07-e0e042034401
-- title:
--   Boundary Limit: limit of data
-- statement:
--   The Boundary Limit construction uses the limit of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PeriodDecompositionNearBoundary.lean#L62-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PeriodDecompositionNearBoundary.lean#L62-L251

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_b1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsKerProjStatement
import Definitions.hex_1a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartWSaturatedAndContinuousSectionStatement
import Definitions.hex_b9.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartWOfContinuousPeriodStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_0f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterionStatement
import Definitions.hex_2a.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousChangeOfFrameStatement
import Definitions.hex_f7.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetMulNormSqDetStatement
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetImEqZeroStatement
import Definitions.hex_33.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFamilyInIdealOfIsOFamilyStatement
import Definitions.hex_e0.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NzEqNzOfAndPosStatement
import Definitions.hex_98.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosOfSemidefiniteTransversalStatement
import Definitions.hex_2b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentAppendIndependentSpanStatement
import Definitions.hex_07.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQHermitianAndRealPairingStatement
import Definitions.hex_c1.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolutionStatement
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.limit_of_data : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (L : ActPeriods E n a g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (m : ℕ) (b : Ψ → Fin m → (Fin n → ℂ) → Fin g → ℂ) (W I : Submodule (𝓞 E) Λ) (per : W →+ (Fin g → ℂ)) (s : W → (Fin n → ℂ) → Fin g → ℂ) (Hb : Matrix (Fin g) (Fin g) ℂ) (Qm : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (ρ : ℝ), IsCMFam σ → IsEigFrames (Metric.ball 0 1) L.B σ b → I ≤ W → (∀ x ∈ I, ∀ y ∈ I, L.toLogPeriods.E x y = 0) → Function.Injective per → (∀ (c : 𝓞 E) (x : W), per (c • x) = L.B 0 c (per x)) → (∀ x : W, ContinuousAt (s x) 0 ∧ s x 0 = per x ∧ ∀ w ∈ logCover L.a_le, s x (expCover a w) = L.P w x) → Hb.IsHermitian → (∀ v : Fin g → ℂ, 0 ≤ (v ⬝ᵥ Hb *ᵥ star v).re ∧ ((v ⬝ᵥ Hb *ᵥ star v).re = 0 → v ∈ Submodule.span ℂ {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x})) → ContinuousAt Qm 0 → Qm 0 = Hb → 0 < ρ → (∀ w ∈ logCover L.a_le, ‖expCover a w‖ < ρ → ∀ y : Fin g → ℂ, ∃ p : Fin g → ℂ, p - y ∈ Submodule.span ℂ (L.P w '' (I : Set Λ)) ∧ (∀ x ∈ I, p ⬝ᵥ L.H (expCover a w) *ᵥ star (L.P w x) = 0) ∧ ∀ y' : Fin g → ℂ, y' ⬝ᵥ L.H (expCover a w) *ᵥ star p = y' ⬝ᵥ Qm (expCover a w) *ᵥ star y) → ∀ ν : ℝ, PhiNormSq (L.B 0) (fun x y => y ⬝ᵥ Hb *ᵥ star x) (AddSubgroup.closure {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x}) 1 σ (fun τ i => b τ i 0) ν → 0 < ν ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ w (hw : w ∈ logCover L.a_le), ‖expCover a w‖ < δ → |(L.riem w hw).logDet (fun τ i => b τ i (expCover a w)) - Real.log ((L.riem w hw).nz σ I) - Real.log ν| < ε := by sorry
