-- Prove2me | Theorems.hex_85.hex_a0.Thm_P2M_GlobalTheory_UnipThetaTermX_mul_vecMulVec__80669e7d96c8
-- name    : P2M_GlobalTheory_UnipThetaTermX_mul_vecMulVec__80669e7d96c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:53:09.755744+00:00
-- url     : https://prove2.me/theorems/85a0301e-3a3b-54ba-91a3-2349b406f122
-- title:
--   P2 M Global Theory Unip Theta Term X mul vec Mul Vec  80669e7d96c8: P2 M Global Theory Unip Theta Term X mul vec Mul Vec  80669e7d96c8
-- statement:
--   The P2 M Global Theory Unip Theta Term X mul vec Mul Vec  80669e7d96c8 construction uses the P2 M Global Theory Unip Theta Term X mul vec Mul Vec  80669e7d96c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentNinth.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentNinth.lean#L110-L114

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentNinth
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
open GlobalTheory GlobalTheory.UnipThetaTermX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_UnipThetaTermX_mul_vecMulVec__80669e7d96c8 {n d : ℕ} (h : Matrix (Fin n) (Fin n) E) (y : Fin n → E) (w : Fin d → E) :
    h * Matrix.vecMulVec y w = Matrix.vecMulVec (h *ᵥ y) w := by sorry

alias «GlobalTheory».«UnipThetaTermX».«mul_vecMulVec'» := P2M_GlobalTheory_UnipThetaTermX_mul_vecMulVec__80669e7d96c8
