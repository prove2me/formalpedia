-- Prove2me | Theorems.hex_ab.hex_ed.Thm_GlobalTheory_ThK_ConeLocInt_continuous_crdV
-- name    : GlobalTheory.ThK.ConeLocInt.continuous_crdV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:40:24.680306+00:00
-- url     : https://prove2.me/theorems/abedef40-79e3-5b70-856a-116dd258c777
-- title:
--   Cone Loc Int: continuous crd V
-- statement:
--   The Cone Loc Int construction uses the continuous crd V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationLocal.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationLocal.lean#L76-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_d0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingModelsCompatibleEval
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompactStatement
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeLocInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeLocInt.continuous_crdV (v : Pl F) : Continuous (crdV E v) := by sorry
