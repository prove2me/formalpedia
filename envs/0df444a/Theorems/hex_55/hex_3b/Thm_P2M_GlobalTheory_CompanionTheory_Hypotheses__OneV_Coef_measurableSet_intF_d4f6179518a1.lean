-- Prove2me | Theorems.hex_55.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_measurableSet_intF_d4f6179518a1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_measurableSet_intF_d4f6179518a1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:08:34.95552+00:00
-- url     : https://prove2.me/theorems/553b8ffc-8869-50c2-940b-b06721bfbf94
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef measurable Set int F d4f6179518a1: P2 M Global Theory Companion Theory Hypotheses  One V Coef measurable Set int F d4f6179518a1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef measurable Set int F d4f6179518a1 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef measurable Set int F d4f6179518a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableSetIntF.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableSetIntF.lean#L20-L31

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_eb.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableSetIntF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_measurableSet_intF_d4f6179518a1 (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : MeasurableSet (intF (F := F) S) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«measurableSet_intF» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_measurableSet_intF_d4f6179518a1
