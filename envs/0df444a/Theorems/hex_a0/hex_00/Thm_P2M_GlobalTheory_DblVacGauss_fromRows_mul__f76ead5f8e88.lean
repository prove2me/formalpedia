-- Prove2me | Theorems.hex_a0.hex_00.Thm_P2M_GlobalTheory_DblVacGauss_fromRows_mul__f76ead5f8e88
-- name    : P2M_GlobalTheory_DblVacGauss_fromRows_mul__f76ead5f8e88
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:32.418808+00:00
-- url     : https://prove2.me/theorems/a00027a1-1e5f-518a-b1ed-0ffd25de1e35
-- title:
--   P2 M Global Theory Dbl Vac Gauss from Rows mul  f76ead5f8e88: P2 M Global Theory Dbl Vac Gauss from Rows mul  f76ead5f8e88
-- statement:
--   The P2 M Global Theory Dbl Vac Gauss from Rows mul  f76ead5f8e88 construction uses the P2 M Global Theory Dbl Vac Gauss from Rows mul  f76ead5f8e88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumStabilizerGaussDecompositionBigCell.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumStabilizerGaussDecompositionBigCell.lean#L165-L167

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacGauss
open GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem P2M_GlobalTheory_DblVacGauss_fromRows_mul__f76ead5f8e88 {d : ℕ} (X Y B : Matrix (Fin d) (Fin d) (AE F E)) :
    Matrix.fromRows X Y * B = Matrix.fromRows (X * B) (Y * B) := by sorry

alias «GlobalTheory».«DblVacGauss».«fromRows_mul'» := P2M_GlobalTheory_DblVacGauss_fromRows_mul__f76ead5f8e88
