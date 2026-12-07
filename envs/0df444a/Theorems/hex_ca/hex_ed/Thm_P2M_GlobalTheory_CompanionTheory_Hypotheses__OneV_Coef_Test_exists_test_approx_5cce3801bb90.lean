-- Prove2me | Theorems.hex_ca.hex_ed.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_exists_test_approx_5cce3801bb90
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_exists_test_approx_5cce3801bb90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:16.19012+00:00
-- url     : https://prove2.me/theorems/caed3bb3-0f57-5205-a3c6-1e2a8edfe9fc
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test exists test approx 5cce3801bb90: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test exists test approx 5cce3801bb90
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test exists test approx 5cce3801bb90 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test exists test approx 5cce3801bb90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanHaarScalingNorm.lean#L174-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanHaarScalingNorm.lean#L174-L344

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_d3.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterTrivialAlmostEverywhereStatement
import Definitions.hex_5a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAnnihilatorSelfDualVolumeStatement
import Definitions.hex_b3.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicAnnihilatorBoxProductStatement
import Definitions.hex_35.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemAnnihilatorSmallBallEventuallyStatement
import Definitions.hex_8a.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteAdeleBoxMeasureProductStatement
import Definitions.hex_64.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanFourierApproximateIdentityStatement
import Definitions.hex_1d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NormalisedFourierBumpLimitStatement
import Definitions.hex_4f.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicIntegrableProductIndicatorStatement
import Definitions.hex_c0.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsRealApproximateIdentityStatement
import Definitions.hex_be.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NumberFieldApproximateIdentityStatement
import Definitions.hex_8c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GaloisUnramifiedOutsideDescendsFiniteStatement
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
open scoped TensorProduct ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_exists_test_approx_5cce3801bb90 : ∀ (F : Type) [Field F] [NumberField F], NumberField.IsTotallyReal F → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ db : Measure (AF F), IsCovolOne db → ∀ (laminf : Measure (Ainf F)) (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), GlobalTheory.CompanionTheory.SW.IsStdInf laminf → (∀ v, GlobalTheory.CompanionTheory.SW.IsStdV v (lam v)) → ∃ S₁ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₁ ⊆ S → ∃ (ρ : ℕ → Ainf F → ℝ) (U : ℕ → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)), (∀ k, Continuous (ρ k) ∧ HasCompactSupport (ρ k) ∧ (∀ y, 0 ≤ ρ k y) ∧ 0 < ∫ y, ρ k y ∂laminf) ∧ Filter.Tendsto (fun k => tsupport (ρ k)) Filter.atTop (nhds (0 : Ainf F)).smallSets ∧ (∀ k v, IsCompact (U k v) ∧ IsOpen (U k v) ∧ (0 : Fv F v) ∈ U k v) ∧ (∀ v, Filter.Tendsto (fun k => U k v) Filter.atTop (nhds (0 : Fv F v)).smallSets) ∧ (∀ k, Integrable (Coef.fouA ψ db (Coef.testT (ρ k) S (U k))) db ∧ ∀ z, ∫ b, Coef.fouA ψ db (Coef.testT (ρ k) S (U k)) b * ψ (b * z) ∂db = Coef.testT (ρ k) S (U k) (-z)) ∧ (∀ k, ∫ y, Coef.testT (ρ k) S (U k) y ∂db = ((∫ y, ρ k y ∂laminf : ℝ) : ℂ) * ∏ v ∈ S, (((lam v) (U k v)).toReal : ℂ)) ∧ (∀ k b, ‖Coef.fouA ψ db (Coef.testT (ρ k) S (U k)) b‖ ≤ ‖∫ y, Coef.testT (ρ k) S (U k) y ∂db‖) ∧ ∀ b, Filter.Tendsto (fun k => Coef.fouA ψ db (Coef.testT (ρ k) S (U k)) b / ∫ y, Coef.testT (ρ k) S (U k) y ∂db) Filter.atTop (nhds ((Coef.intF S).indicator (fun _ => (1 : ℂ)) (sndA F b))) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«exists_test_approx» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_exists_test_approx_5cce3801bb90
