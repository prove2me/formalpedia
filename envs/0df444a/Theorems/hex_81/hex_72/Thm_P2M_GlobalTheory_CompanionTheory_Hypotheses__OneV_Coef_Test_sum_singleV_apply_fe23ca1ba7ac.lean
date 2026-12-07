-- Prove2me | Theorems.hex_81.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_sum_singleV_apply_fe23ca1ba7ac
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_sum_singleV_apply_fe23ca1ba7ac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:03.009487+00:00
-- url     : https://prove2.me/theorems/8172aa1f-990a-50be-b500-3538c1c9d829
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test sum single V apply fe23ca1ba7ac: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test sum single V apply fe23ca1ba7ac
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test sum single V apply fe23ca1ba7ac construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test sum single V apply fe23ca1ba7ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemAnnihilatorSmallBallEventually.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemAnnihilatorSmallBallEventually.lean#L34-L43

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_5a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAnnihilatorSelfDualVolumeStatement
import Definitions.hex_20.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemAnnihilatorSmallBallEventually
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_sum_singleV_apply_fe23ca1ba7ac (T : Finset (HeightOneSpectrum (𝓞 F))) (c : Af F) (w : HeightOneSpectrum (𝓞 F)) :
    (∑ v ∈ T, singleV F v (c v)) w = if w ∈ T then c w else 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«sum_singleV_apply» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_sum_singleV_apply_fe23ca1ba7ac
