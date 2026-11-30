-- Prove2me | Theorems.hex_8a.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_at_point
-- name    : GlobalTheory.CompanionTheory.Ar.RiemannLimit.at_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:58:56.291855+00:00
-- url     : https://prove2.me/theorems/8a9beb01-6aa5-5bff-b696-d9c4be23f820
-- title:
--   Riemann Limit: at point
-- statement:
--   The Riemann Limit construction uses the at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodLimit.lean#L214-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodLimit.lean#L214-L558

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_42.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasisStatement
import Definitions.hex_5e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBoundStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RiemannLimit
open GroundTheory.Heights₂.Heights.Regular

theorem GlobalTheory.CompanionTheory.Ar.RiemannLimit.at_point {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
    (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (c K ρ : ℝ) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1)
    (hE : ∀ i j, L.E (bas (.inl i)) (bas (.inl j)) = 0 ∧ L.E (bas (.inr i)) (bas (.inr j)) = 0 ∧
      L.E (bas (.inl i)) (bas (.inr j)) = if i = j then -1 else 0)
    (hAc : ContinuousOn A (Metric.ball 0 1)) (hTc : ContinuousOn T0 (Metric.ball 0 1))
    (hK : 0 ≤ K)
    (hAinv : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, (A z).det ≠ 0 ∧
      ∀ y : Fin g → ℂ, ∑ i, ‖y i‖ ^ 2 ≤ K * ∑ i, ‖((A z)ᵀ *ᵥ y) i‖ ^ 2)
    (hB : ∀ j, ((B j).map (fun x : ℤ => (x : ℝ))).PosSemidef)
    (hY : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, ∀ l : Fin a → ℂ,
      (∀ j, Complex.exp (l j) = z (Fin.castLE L.a_le j)) →
      ((T0 z + ∑ j, (l j / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ))).map
        Complex.im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef)
    (hsym : ∀ w ∈ logCover L.a_le, (T0 (expCover a w) + ∑ j, (w (Fin.castLE L.a_le j) /
      (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ)))ᵀ =
      T0 (expCover a w) + ∑ j, (w (Fin.castLE L.a_le j) /
      (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ)))
    (hP : ∀ w ∈ logCover L.a_le, ∀ x, L.P w x = (A (expCover a w))ᵀ *ᵥ (cst (uCo bas x) +
      (T0 (expCover a w) + ∑ j, (w (Fin.castLE L.a_le j) / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ cst (vCo bas x)))
    (z : Fin n → ℂ) (hz : z ∈ Metric.ball (0 : Fin n → ℂ) ρ) :
    ∃ (ws : ℕ → Fin n → ℂ) (W : Submodule ℤ Λ) (per : W →+ (Fin g → ℂ)), (∀ m, ws m ∈ logCover L.a_le) ∧ Tendsto (fun m => expCover a (ws m)) atTop (𝓝 z) ∧ (∀ x : W, Tendsto (fun m => L.P (ws m) x) atTop (𝓝 (per x))) ∧ (∀ (x : ℕ → Λ) (p : Fin g → ℂ), Tendsto (fun m => L.P (ws m) (x m)) atTop (𝓝 p) → ∃ x₀ : W, p = per x₀ ∧ ∀ᶠ m in atTop, x m = x₀) ∧ (∀ φ : W →+ ℤ, (∀ x : W, (∀ x' : W, L.E x x' = 0) → φ x = 0) → ∃ x₀ : W, ∀ x : W, φ x = L.E x₀ x) ∧ ∀ Hb : Matrix (Fin g) (Fin g) ℂ, Hb.IsHermitian → (∀ x x' : W, (per x ⬝ᵥ Hb *ᵥ star (per x')).im = L.E x x') → (∀ x : W, (∀ x' : W, L.E x x' = 0) → Hb *ᵥ star (per x) = 0) → ∀ v : Fin g → ℂ, 0 ≤ (v ⬝ᵥ Hb *ᵥ star v).re ∧ (v ⬝ᵥ Hb *ᵥ star v).re ≤ (c⁻¹ * K) * ∑ i, ‖v i‖ ^ 2 ∧ ((v ⬝ᵥ Hb *ᵥ star v).re = 0 → v ∈ Submodule.span ℂ {p | ∃ x : W, (∀ x' : W, L.E x x' = 0) ∧ p = per x}) := by sorry
