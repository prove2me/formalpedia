-- Prove2me | Theorems.hex_8b.hex_c5.Thm_GlobalTheory_LeviModulus_CharVec_absE_det_eq_one
-- name    : GlobalTheory.LeviModulus.CharVec.absE_det_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:04:16.329951+00:00
-- url     : https://prove2.me/theorems/8bc5aaf7-2dfb-53af-a1a5-12b0088f1618
-- title:
--   Char Vec: abs E det eq one
-- statement:
--   The Char Vec construction uses the abs E det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarScalingLinearEquivUnit.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarScalingLinearEquivUnit.lean#L39-L61

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingLinearEquivUnit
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.CharVec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviModulus.CharVec.absE_det_eq_one (σ : E →ₐ[F] E) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : J.det ≠ 0) (g : UA σ J) :
    absE F E (Matrix.GeneralLinearGroup.det g.1) = 1 := by sorry
