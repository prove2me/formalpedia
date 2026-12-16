-- Prove2me | Theorems.hex_49.hex_7d.Thm_GlobalTheory_ConeSmallMero_continuous_ht
-- name    : GlobalTheory.ConeSmallMero.continuous_ht
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:59:29.810657+00:00
-- url     : https://prove2.me/theorems/497d1d8f-efdc-502c-9b60-b7a206d71b22
-- title:
--   Cone Small Mero: continuous ht
-- statement:
--   The Cone Small Mero construction uses the continuous ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinThetaPairingStabilizer.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinThetaPairingStabilizer.lean#L45-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmetic
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariantStatement
import Definitions.hex_75.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicIdentityContinuationStatement
import Definitions.hex_09.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuationStatement
import Definitions.hex_a4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurableStatement
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinMeromorphicContinuationStatement
import Definitions.hex_2e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParamIntegralStatement
import Definitions.hex_27.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinThetaPairingStabilizer
import Theorems.hex_fb.hex_51.Thm_GlobalTheory_ConeSmallMeas_continuous_ht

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
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMero
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ConeSmallMero.continuous_ht (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    Continuous fun g : UA σ J => (ht g : ℝ) := by sorry
