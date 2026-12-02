-- Prove2me | Theorems.hex_62.hex_0f.Thm_GlobalTheory_KernHol_anti_frames
-- name    : GlobalTheory.KernHol.anti_frames
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:06:34.034155+00:00
-- url     : https://prove2.me/theorems/620f5540-6fcb-5c52-a819-a57eea17608d
-- title:
--   Kern Hol: anti frames
-- statement:
--   The Kern Hol construction uses the anti frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L160-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L160-L223

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.KernHol.anti_frames {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom) (τ : X.Ψ) :
    ((2 * I)⁻¹ * (τ.1 X.κ0 / 4)) • (diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) *
      ((aLin X x₁ x₂ τ)⁻¹ᵀ * X.Gm.map τ.1 * (imH (dblZ X x₁ x₂ τ))⁻¹ * X.Gm.map τ.1 *
        (aAnti X x₁ x₂ τ)⁻¹) +
      ((aLin X x₁ x₂ τ)⁻¹ᵀ * X.Gm.map τ.1 * (imH (dblZ X x₁ x₂ τ))⁻¹ * X.Gm.map τ.1 *
        (aAnti X x₁ x₂ τ)⁻¹) * diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ))) =
      (aLin X x₁ x₂ τ)⁻¹ᵀ * X.Gm.map τ.1 * (aAnti X x₁ x₂ τ)⁻¹ := by sorry
