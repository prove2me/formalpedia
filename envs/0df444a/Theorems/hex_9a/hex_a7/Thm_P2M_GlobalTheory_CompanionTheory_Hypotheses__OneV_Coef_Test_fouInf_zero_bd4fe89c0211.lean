-- Prove2me | Theorems.hex_9a.hex_a7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_fouInf_zero_bd4fe89c0211
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_fouInf_zero_bd4fe89c0211
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:01.258829+00:00
-- url     : https://prove2.me/theorems/9aa70701-d816-50a0-a1e7-0606b46a5063
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test fou Inf zero bd4fe89c0211: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test fou Inf zero bd4fe89c0211
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test fou Inf zero bd4fe89c0211 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test fou Inf zero bd4fe89c0211 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanHaarScalingNorm.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanHaarScalingNorm.lean#L126-L129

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_fouInf_zero_bd4fe89c0211 {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (lam : Measure (Ainf F))
    (ρ : Ainf F → ℝ) : fouInf ψ lam ρ 0 = ((∫ y, ρ y ∂lam : ℝ) : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«fouInf_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_fouInf_zero_bd4fe89c0211
