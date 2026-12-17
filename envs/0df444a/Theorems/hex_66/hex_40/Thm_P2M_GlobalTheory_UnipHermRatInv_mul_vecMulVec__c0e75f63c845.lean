-- Prove2me | Theorems.hex_66.hex_40.Thm_P2M_GlobalTheory_UnipHermRatInv_mul_vecMulVec__c0e75f63c845
-- name    : P2M_GlobalTheory_UnipHermRatInv_mul_vecMulVec__c0e75f63c845
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:41:25.548521+00:00
-- url     : https://prove2.me/theorems/66402d5b-766e-5d58-81ea-8ee220845501
-- title:
--   P2 M Global Theory Unip Herm Rat Inv mul vec Mul Vec  c0e75f63c845: P2 M Global Theory Unip Herm Rat Inv mul vec Mul Vec  c0e75f63c845
-- statement:
--   The P2 M Global Theory Unip Herm Rat Inv mul vec Mul Vec  c0e75f63c845 construction uses the P2 M Global Theory Unip Herm Rat Inv mul vec Mul Vec  c0e75f63c845 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentThirteenth.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentThirteenth.lean#L106-L110

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_41.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentThirteenth
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.UnipHermRatInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_UnipHermRatInv_mul_vecMulVec__c0e75f63c845 {n m d : ℕ} (G : Matrix (Fin n) (Fin m) E) (y : Fin m → E) (w : Fin d → E) :
    G * Matrix.vecMulVec y w = Matrix.vecMulVec (G *ᵥ y) w := by sorry

alias «GlobalTheory».«UnipHermRatInv».«mul_vecMulVec'» := P2M_GlobalTheory_UnipHermRatInv_mul_vecMulVec__c0e75f63c845
