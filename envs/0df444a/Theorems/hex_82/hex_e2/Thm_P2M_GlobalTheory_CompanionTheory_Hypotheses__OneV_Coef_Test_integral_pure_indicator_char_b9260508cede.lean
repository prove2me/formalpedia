-- Prove2me | Theorems.hex_82.hex_e2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_pure_indicator_char_b9260508cede
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_pure_indicator_char_b9260508cede
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:04.974322+00:00
-- url     : https://prove2.me/theorems/82e27e85-5918-59ec-9412-801d57a2681b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral pure indicator char b9260508cede: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral pure indicator char
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral pure indicator char b9260508cede construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral pure indicator char b9260508cede property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicIntegrableProductIndicator.lean#L14-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicIntegrableProductIndicator.lean#L14-L56

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_0c.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicIntegrableProductIndicator
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_pure_indicator_char_b9260508cede : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ (db : Measure (AF F)) (laminf : Measure (Ainf F)) (lf : Measure (Af F)), laminf.IsAddHaarMeasure → lf.IsAddHaarMeasure → ∀ e : (Ainf F × Af F) ≃ᵐ AF F, (∀ p, e p = pairA F p.1 p.2) → MeasurePreserving e (laminf.prod lf) db → ∀ (g : Ainf F → ℂ) (B : AddSubgroup (Af F)), MeasurableSet (B : Set (Af F)) → lf (B : Set (Af F)) ≠ ⊤ → ∀ b : AF F, ∫ y, (g (fstA F y) * (B : Set (Af F)).indicator (fun _ => (1 : ℂ)) (sndA F y)) * ψ (y * b) ∂db = (∫ x, g x * psiInf F ψ (x * fstA F b) ∂laminf) * ((lf (B : Set (Af F))).toReal : ℂ) * (annF ψ (B : Set (Af F))).indicator (fun _ => (1 : ℂ)) (sndA F b) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«integral_pure_indicator_char» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_pure_indicator_char_b9260508cede
