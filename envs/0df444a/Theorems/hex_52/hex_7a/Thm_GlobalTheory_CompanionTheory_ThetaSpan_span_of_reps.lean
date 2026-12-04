-- Prove2me | Theorems.hex_52.hex_7a.Thm_GlobalTheory_CompanionTheory_ThetaSpan_span_of_reps
-- name    : GlobalTheory.CompanionTheory.ThetaSpan.span_of_reps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:12:00.290579+00:00
-- url     : https://prove2.me/theorems/527a68ac-ca99-5a22-91ce-26000eb94664
-- title:
--   Theta Span: span of reps
-- statement:
--   The Theta Span construction uses the span of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L400-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L400-L478

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.CompanionTheory.ThetaSpan.span_of_reps (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re)
    (χ : Λ → ℂ) (hχ : ∀ l, ‖χ l‖ = 1)
    (hint : ∀ l l' : Λ, ∃ k : ℤ, (hh Hm l l').im = k)
    (huni : ∀ w : Fin g → ℂ, (∀ l : Λ, ∃ k : ℤ, (hh Hm w l).im = k) → w ∈ Λ)
    (m : ℕ) (hm : 1 ≤ m) (θ : (Fin g → ℂ) → ℂ) (hθd : Differentiable ℂ θ)
    (hθ : ∀ (l : Λ) w, θ (w + l) =
      χ l * cexp (Real.pi * hh Hm w l + Real.pi / 2 * hh Hm l l) * θ w) (hθ0 : θ ≠ 0)
    {Ix : Type} [Fintype Ix] (r : Ix → Fin g → ℂ) (f : Ix → (Fin g → ℂ) → ℂ)
    (hrep : ∀ w : Fin g → ℂ, (m : ℂ) • w ∈ Λ → ∃ i, w - r i ∈ Λ)
    (hfd : ∀ i, Differentiable ℂ (f i))
    (hnorm : ∀ i w, ‖f i w‖ * Real.exp (-(Real.pi * ((m ^ 2 : ℕ) : ℝ) / 2) * (hh Hm w w).re) =
      ‖θ (r i + (m : ℂ) • w)‖ * Real.exp (-(Real.pi * ((1 : ℕ) : ℝ) / 2) *
        (hh Hm (r i + (m : ℂ) • w) (r i + (m : ℂ) • w)).re))
    (hfl : ∀ i (l : Λ) z, f i (z + l) =
      (χ l * cexp (Real.pi * hh Hm z l + Real.pi / 2 * hh Hm l l)) ^ (m ^ 2) * f i z)
    (F : (Fin g → ℂ) → ℂ) (hFd : Differentiable ℂ F)
    (hFl : ∀ (l : Λ) z, F (z + l) =
      (χ l * cexp (Real.pi * hh Hm z l + Real.pi / 2 * hh Hm l l)) ^ (m ^ 2) * F z) :
    ∃ c : Ix → ℂ, F = ∑ i, c i • f i := by sorry
