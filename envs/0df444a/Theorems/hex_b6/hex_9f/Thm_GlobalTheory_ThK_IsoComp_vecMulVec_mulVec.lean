-- Prove2me | Theorems.hex_b6.hex_9f.Thm_GlobalTheory_ThK_IsoComp_vecMulVec_mulVec
-- name    : GlobalTheory.ThK.IsoComp.vecMulVec_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:17:26.097502+00:00
-- url     : https://prove2.me/theorems/b69f0c9c-c8f1-5275-b59e-4ecd04ea47bd
-- title:
--   Iso Comp: vec Mul Vec mul Vec
-- statement:
--   The Iso Comp construction uses the vec Mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationSeesaw.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationSeesaw.lean#L22-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtensionStatement
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenCompatibleStatement
import Definitions.hex_29.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsPairPlaneAdaptedGoodStatement
import Definitions.hex_15.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMapExistsSignatureModelsStatement
import Definitions.hex_5d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationSeesaw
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.IsoComp.vecMulVec_mulVec {m k l : ℕ} (a : Fin m → AE F E) (P : Matrix (Fin k) (Fin l) (AE F E)) (z : Fin l → AE F E) :
    Matrix.vecMulVec a (P *ᵥ z) = Matrix.vecMulVec a z * Pᵀ := by sorry
