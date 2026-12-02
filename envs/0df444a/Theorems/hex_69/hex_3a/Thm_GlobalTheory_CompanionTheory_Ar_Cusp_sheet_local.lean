-- Prove2me | Theorems.hex_69.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sheet_local
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.sheet_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:10:23.836516+00:00
-- url     : https://prove2.me/theorems/693a0e7a-4015-5772-a5ae-a1c2ec62a757
-- title:
--   Cusp: sheet local
-- statement:
--   The Cusp construction uses the sheet local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetCoverOfArithmeticVariety.lean#L208-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetCoverOfArithmeticVariety.lean#L208-L296

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOnNhdOfDifferentiableOn
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Definitions.hex_50.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetCoverOfArithmeticVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.sheet_local : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (MRing J)) (n : ℕ) (Ψ : (((k : K) → J k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (V : Set (Fin n → ℂ)) (γ : (Fin n → ℂ) → (Σ k, J k) → ℂ) (t : Fin n → ℂ), IsArithVar P (n + 1) → IsOpen V → DifferentiableOn ℂ γ V → (∀ t ∈ V, γ t ∈ mcPts P) → t ∈ sheetReg Ψ γ V → ∃ (τ : (Fin n → ℂ) → Fin n → ℂ) (σ : (Fin n → ℂ) → (Σ k, J k) → ℂ) (c : K → (Fin n → ℂ) → ℂ), AnalyticAt ℂ τ (sheetProj Ψ γ t) ∧ τ (sheetProj Ψ γ t) = t ∧ ‖LinearMap.det ((fderiv ℂ τ (sheetProj Ψ γ t) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))‖ ^ 2 * jacN (sheetProj Ψ γ) t = 1 ∧ AnalyticAt ℂ (fun y => γ (τ y)) (sheetProj Ψ γ t) ∧ IsSheet P Ψ (sheetProj Ψ γ t) (sheetNorm Ψ (γ t)) σ ∧ (∀ k, AnalyticAt ℂ (c k) (sheetProj Ψ γ t)) ∧ (∀ k, c k (sheetProj Ψ γ t) ≠ 0) ∧ ∀ᶠ y' in 𝓝 (sheetProj Ψ γ t), σ y' = GroundTheory.Heights₂.Heights.LowerBoundFree.torusSmul (fun k => c k y') (γ (τ y')) := by sorry
