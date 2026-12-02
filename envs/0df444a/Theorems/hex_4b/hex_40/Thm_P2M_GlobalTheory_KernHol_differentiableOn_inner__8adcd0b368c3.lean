-- Prove2me | Theorems.hex_4b.hex_40.Thm_P2M_GlobalTheory_KernHol_differentiableOn_inner__8adcd0b368c3
-- name    : P2M_GlobalTheory_KernHol_differentiableOn_inner__8adcd0b368c3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:06:39.040443+00:00
-- url     : https://prove2.me/theorems/4b404eef-d59a-5755-bf29-86824bcf7832
-- title:
--   P2 M Global Theory Kern Hol differentiable On inner  8adcd0b368c3: P2 M Global Theory Kern Hol differentiable On inner  8adcd0b368c3
-- statement:
--   The P2 M Global Theory Kern Hol differentiable On inner  8adcd0b368c3 construction uses the P2 M Global Theory Kern Hol differentiable On inner  8adcd0b368c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L329-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L329-L334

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

theorem P2M_GlobalTheory_KernHol_differentiableOn_inner__8adcd0b368c3 (Q : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) {x₂ : Frame X.Ψ r}
    (h₂ : x₂ ∈ X.dom) : DifferentiableOn ℂ
      (fun p : Frame X.Ψ r × (Fin n → Fin g → ℂ) => inner₂ X hr idx Q p.1 x₂ p.2)
      (X.dom ×ˢ Set.univ) := by sorry

alias «GlobalTheory».«KernHol».«differentiableOn_inner₂» := P2M_GlobalTheory_KernHol_differentiableOn_inner__8adcd0b368c3
