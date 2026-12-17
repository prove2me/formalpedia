-- Prove2me | Theorems.hex_49.hex_cc.Thm_P2M_GlobalTheory_StdRead_CharMul_det_mul__f87f9755d13b
-- name    : P2M_GlobalTheory_StdRead_CharMul_det_mul__f87f9755d13b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:49:27.66816+00:00
-- url     : https://prove2.me/theorems/49cc052a-6c76-553b-b659-758b97277494
-- title:
--   P2 M Global Theory Std Read Char Mul det mul  f87f9755d13b: P2 M Global Theory Std Read Char Mul det mul  f87f9755d13b
-- statement:
--   The P2 M Global Theory Std Read Char Mul det mul  f87f9755d13b construction uses the P2 M Global Theory Std Read Char Mul det mul  f87f9755d13b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitDetCharIndicatorMulIntegralFrame.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitDetCharIndicatorMulIntegralFrame.lean#L35-L37

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigen
import Definitions.hex_b5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDetCharIndicatorMulIntegralFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
noncomputable section
open GlobalTheory GlobalTheory.StdRead GlobalTheory.StdRead.CharMul
variable {D : D7}

theorem P2M_GlobalTheory_StdRead_CharMul_det_mul__f87f9755d13b {R : Type} [CommRing R] {k : ℕ} (A B : Matrix (Fin k) (Fin k) R) :
    (HMul.hMul A B).det = A.det * B.det := by sorry

alias «GlobalTheory».«StdRead».«CharMul».«det_mul'» := P2M_GlobalTheory_StdRead_CharMul_det_mul__f87f9755d13b
