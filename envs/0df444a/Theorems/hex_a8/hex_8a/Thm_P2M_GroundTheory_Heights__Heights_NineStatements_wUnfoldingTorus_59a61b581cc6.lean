-- Prove2me | Theorems.hex_a8.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingTorus_59a61b581cc6
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingTorus_59a61b581cc6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:31.089235+00:00
-- url     : https://prove2.me/theorems/a88ae602-6470-5ec5-b924-4293ffe31b0d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Torus 59a61b581cc6: P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Torus 59a61b581cc6
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Torus 59a61b581cc6 construction uses the P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Torus 59a61b581cc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L69-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L69-L144

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Definitions.hex_b3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfoldingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder
universe u
open GroundTheory.Heights₂.Heights.FiniteCovolume
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingTorus_59a61b581cc6 (h : HermitianForm F E W) (v : Basis ι E W)
    (h₁ : ∀ M : Majorant h v,
      UnfoldAlongSubgroup.Statement (archUnitary h v) ((InfinitePlace E → ℂ) × M.stab))
    (h₂ : HaarParabolicCoordinates.Statement h v) (h₃ : StabilizerCovolumeFinite.Statement h v)
    (M : Majorant h v) (c : InfinitePlace E → ℝ) (μ : Measure (archUnitary h v)) [μ.IsHaarMeasure]
    (D : ℕ) (La : AddSubgroup W) (x₀ : W) (hLa : IsDIntegral h D La) (hx₀ : x₀ ∈ La) (hne : x₀ ≠ 0)
    (hiso : h.toSesq x₀ x₀ = 0) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ c₀ < ⊤ ∧ ∀ FD : Set (archUnitary h v),
      IsFundamentalDomain (vecStabGroup h v La x₀) FD μ → ∀ t : ℝ, 0 < t →
        μ (FD ∩ {g | wlen M c (invApply g (vecAt v x₀)) < t}) =
          c₀ * ∫⁻ b : InfinitePlace E → ℂ,
            {b : InfinitePlace E → ℂ | wlen M c (fun w => b w • vecAt v x₀ w) < t}.indicator
              (fun b => ∏ w, ‖b w‖ₑ ^ (2 * (finrank E W - 2))) b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«wUnfoldingTorus» := P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingTorus_59a61b581cc6
