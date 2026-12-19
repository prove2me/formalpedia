-- Prove2me | Theorems.hex_57.hex_67.Thm_GlobalTheory_ThKIsoSwap_thetaSum_smul
-- name    : GlobalTheory.ThKIsoSwap.thetaSum_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:51:55.779589+00:00
-- url     : https://prove2.me/theorems/5767dbdc-87fa-550d-99fd-fa9489a7af3f
-- title:
--   Th KIso Swap: theta Sum smul
-- statement:
--   The Th KIso Swap construction uses the theta Sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationCompatibleLevi.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationCompatibleLevi.lean#L37-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_7c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenExtensionStatement
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLinearHeightFormStatement
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenLiftStatement
import Definitions.hex_c1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measUA
open GlobalTheory GlobalTheory.ThKIsoSwap

theorem GlobalTheory.ThKIsoSwap.thetaSum_smul {F : Type} [Field F] [NumberField F] {κ : Type} (c : ℂ) (Φ : (κ → AF F) → ℂ) :
    thetaSum F (c • Φ) = c * thetaSum F Φ := by sorry
