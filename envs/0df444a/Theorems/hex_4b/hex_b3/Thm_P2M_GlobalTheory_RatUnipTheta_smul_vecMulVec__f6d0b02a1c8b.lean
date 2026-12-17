-- Prove2me | Theorems.hex_4b.hex_b3.Thm_P2M_GlobalTheory_RatUnipTheta_smul_vecMulVec__f6d0b02a1c8b
-- name    : P2M_GlobalTheory_RatUnipTheta_smul_vecMulVec__f6d0b02a1c8b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:42:07.807843+00:00
-- url     : https://prove2.me/theorems/4bb313c6-569e-5da0-9323-2adeb2d87c5b
-- title:
--   P2 M Global Theory Rat Unip Theta smul vec Mul Vec  f6d0b02a1c8b: P2 M Global Theory Rat Unip Theta smul vec Mul Vec  f6d0b02a1c8b
-- statement:
--   The P2 M Global Theory Rat Unip Theta smul vec Mul Vec  f6d0b02a1c8b construction uses the P2 M Global Theory Rat Unip Theta smul vec Mul Vec  f6d0b02a1c8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentEleventh.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentEleventh.lean#L150-L154

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_44.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentEleventh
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
open GlobalTheory GlobalTheory.RatUnipTheta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem P2M_GlobalTheory_RatUnipTheta_smul_vecMulVec__f6d0b02a1c8b {m l : ℕ} (c : E) (x : Fin m → E) (w : Fin l → E) :
    Matrix.vecMulVec (c • x) w = Matrix.vecMulVec x (c • w) := by sorry

alias «GlobalTheory».«RatUnipTheta».«smul_vecMulVec'» := P2M_GlobalTheory_RatUnipTheta_smul_vecMulVec__f6d0b02a1c8b
