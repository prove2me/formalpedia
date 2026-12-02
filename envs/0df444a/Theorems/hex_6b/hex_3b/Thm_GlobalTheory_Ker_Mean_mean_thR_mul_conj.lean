-- Prove2me | Theorems.hex_6b.hex_3b.Thm_GlobalTheory_Ker_Mean_mean_thR_mul_conj
-- name    : GlobalTheory.Ker.Mean.mean_thR_mul_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:24.65971+00:00
-- url     : https://prove2.me/theorems/6b3b9d9b-eaf5-56a5-ae34-95ccd506cc93
-- title:
--   Mean: mean th R mul conj
-- statement:
--   The Mean construction uses the mean th R mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MeanRealTorusNormalisedThetaMulConj.lean#L289-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MeanRealTorusNormalisedThetaMulConj.lean#L289-L391

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_e4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFn
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledGaussianKernelDiagonalTranslationInvarianStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConj
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical Pointwise
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Mean
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (X : Data E r)
  (idx : Fin g ≃ X.Ψ × Fin r) {n : ℕ}

theorem GlobalTheory.Ker.Mean.mean_thR_mul_conj : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N → ∀ Fd : Set (WR X n), IsAddFundamentalDomain (latR X n N) Fd volume → ∀ a b : WR X n, ((volume Fd).toReal : ℂ)⁻¹ * ∫ w in Fd, cexp (π * I * (EFR X w (a - b) : ℝ)) * (thR X bas idx φ₁ x₁ (w + a) * conj (thR X bas idx φ₂ x₂ (w + b))) = dbl X bas idx φ₁ φ₂ 0 * (gaussR X bas idx x₁ (zR X idx x₁ a) * conj (gaussR X bas idx x₂ (zR X idx x₂ b)) * kZero X idx x₁ x₂ (zR X idx x₁ a) (fun k i => conj (zR X idx x₂ b k i))) := by sorry
