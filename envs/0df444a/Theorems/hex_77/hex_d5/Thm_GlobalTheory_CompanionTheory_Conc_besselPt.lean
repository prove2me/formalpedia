-- Prove2me | Theorems.hex_77.hex_d5.Thm_GlobalTheory_CompanionTheory_Conc_besselPt
-- name    : GlobalTheory.CompanionTheory.Conc.besselPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:17.231096+00:00
-- url     : https://prove2.me/theorems/77d5016f-09e2-579b-99d4-c7d2f2c4b217
-- title:
--   Conc: bessel Pt
-- statement:
--   The Conc construction uses the bessel Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelEigenfunctionBound.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelEigenfunctionBound.lean#L138-L145

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_76.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal NNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory.CompanionTheory.Conc.BesselPt

theorem GlobalTheory.CompanionTheory.Conc.besselPt : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) [MeasurableSpace (GA E N)] [BorelSpace (GA E N)] (μ : Measure (GA E N)) [μ.IsHaarMeasure] (α : GA E N → ℂ) (δ : ℝ) (F : Set (GA E N)), Continuous α → HasCompactSupport α → 0 < δ →
  IsFundamentalDomain (latticeGL E N) F μ → ∃ C₀ : ℝ, ∀ ψ : GA E N → ℂ, Continuous ψ → (∀ γ ∈ latticeGL E N, ∀ g, ψ (γ * g) = ψ g) →
  (∃ s : ℂ, δ ≤ ‖s‖ ∧ ∀ x, ∫ y, α y * ψ (x * y) ∂μ = s * ψ x) → (∫⁻ x in F, ‖ψ x‖ₑ ^ 2 ∂μ) = 1 →
  ∀ (x : GA E N) (k : ℕ), {γ : GA E N | γ ∈ latticeGL E N ∧ ∃ a ∈ tsupport α, ∃ b ∈ tsupport α, γ = x * a * b⁻¹ * x⁻¹}.encard ≤ k →
    ‖ψ x‖ ^ 2 ≤ C₀ * k := by sorry
