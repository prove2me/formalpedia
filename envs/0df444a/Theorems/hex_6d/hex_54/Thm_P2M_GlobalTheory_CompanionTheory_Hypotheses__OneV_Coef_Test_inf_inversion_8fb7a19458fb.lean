-- Prove2me | Theorems.hex_6d.hex_54.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_inf_inversion_8fb7a19458fb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_inf_inversion_8fb7a19458fb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:44.909185+00:00
-- url     : https://prove2.me/theorems/6d54589d-3879-5f66-964c-51dd660d1510
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test inf inversion 8fb7a19458fb: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test inf inversion 8fb7a19458fb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test inf inversion 8fb7a19458fb construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test inf inversion 8fb7a19458fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanHaarScalingNorm.lean#L152-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanHaarScalingNorm.lean#L152-L172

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_inf_inversion_8fb7a19458fb {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ)
    (laminf : Measure (Ainf F)) (cinf : ℝ≥0) (hsd : SelfDual (cinf • laminf) (fun s t => psiInf F ψ (s * t)))
    (ρ : Ainf F → ℝ) (hc : Continuous ρ) (hs : HasCompactSupport ρ)
    (hI : Integrable (fouInf ψ laminf ρ) laminf) (t : Ainf F) :
    ((cinf : ℝ) : ℂ) ^ 2 * ∫ x, fouInf ψ laminf ρ x * psiInf F ψ (x * t) ∂laminf = (ρ (-t) : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«inf_inversion» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_inf_inversion_8fb7a19458fb
