-- Prove2me | Theorems.hex_6f.hex_fa.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_meanP
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.meanP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:10:29.976556+00:00
-- url     : https://prove2.me/theorems/6ffa0906-7f47-5563-8029-3ccfafac0d1f
-- title:
--   Unf: mean P
-- statement:
--   The Unf construction uses the mean P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperbolicPlaneUnfoldingIntegral.lean#L60-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperbolicPlaneUnfoldingIntegral.lean#L60-L214

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_51.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitExtensionFundamentalDomainStatement
import Definitions.hex_f3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFibrationVolumeStatement
import Definitions.hex_b2.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelicStatement
import Definitions.hex_53.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitaryMovesIsotropicFrameStatement
import Definitions.hex_c2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumByFirstVectorStatement
import Definitions.hex_15.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicFramesSumByOrbitStatement
import Definitions.hex_9b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumInvariantUnderStabiliserStatement
import Definitions.hex_c3.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicFramesUnitaryStableStatement
import Definitions.hex_ec.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicPlaneUnfoldingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory.CompanionTheory.SW.ThetaStage
set_option maxHeartbeats 2000000

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.meanP : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ n : ℕ, ∀ (μ₁ : Measure (HA (AF F) σ J)) 𝓕₁, IsHaarH F E σ M J μ₁ → IsFDH F E σ M J μ₁ 𝓕₁ → ∀ dA : Measure (Fin 1 → Fin n → AF F ⊗[F] E), IsCovolOne dA → ∀ (Φ : (Fin (n + 1) → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞) (Ψ : (Fin 1 → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞), Measurable Φ → (∀ h : HA (AF F) σ (hypOne J), Ψ (actW (AF F) σ (hypOne J) h (e0 _ M)) = ∫⁻ Y, ∫⁻ a, Φ (actW (AF F) σ (hypOne J) h (consA a Y)) ∂dA ∂(thetaMeas σ J μ₁ 𝓕₁ (framesE σ J (0 : Matrix (Fin n) (Fin n) E)))) → ∃ (μP : Measure (stabilizer₂ (AF F) σ J)) (𝓕P : Set (stabilizer₂ (AF F) σ J)), μP.IsHaarMeasure ∧ IsFundamentalDomain (ratP (AF F) σ J) 𝓕P μP ∧ μP 𝓕P < ⊤ ∧ ∀ g : HA (AF F) σ (hypOne J), (μP 𝓕P)⁻¹ * ∫⁻ u in 𝓕P, phiA σ J n Φ ((u : HA (AF F) σ (hypOne J)) * g) ∂μP = Ψ (actW (AF F) σ (hypOne J) g⁻¹ (e0 _ M)) := by sorry
