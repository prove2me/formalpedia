-- Prove2me | Theorems.hex_d9.hex_bf.Thm_GlobalTheory_StdRead_CharVal_om_split
-- name    : GlobalTheory.StdRead.CharVal.om_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:53:52.353485+00:00
-- url     : https://prove2.me/theorems/d9bfca29-7d3e-56a4-bed4-f8ed23d55c77
-- title:
--   Char Val: om split
-- statement:
--   The Char Val construction uses the om split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralActionUnitCharacterEigen.lean#L195-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralActionUnitCharacterEigen.lean#L195-L208

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_9a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorFixesCosetVector
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Definitions.hex_d2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemHatMul
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigen
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open GlobalTheory GlobalTheory.StdRead GlobalTheory.StdRead.CharVal
open GlobalTheory.BotClassDict (finQ)
variable {D : D7}
variable {δ t0 : ℂ} {Q : ℕ}

theorem GlobalTheory.StdRead.CharVal.om_split (P : Pair D ⊤ δ t0 Q) {k : Formalism.MainNotions.StandardLatticesGL3.GA D P.a} (hk : k ∈ intG D P.a)
    (hs : Formalism.MainNotions.StandardLatticesGL3.SuppSplit D (k : GL (Fin P.a) (Formalism.MainNotions.StandardLatticesGL3.AE D))) (y : (Formalism.MainNotions.StandardLatticesGL3.AE D)ˣ)
    (hy : ∀ q : ℕ, q.Prime → Formalism.MainNotions.StandardLatticesGL3.InertQ D q → Formalism.MainNotions.StandardLatticesGL3.ZeroAt D q ((y : Formalism.MainNotions.StandardLatticesGL3.AE D) - 1))
    (hd : y = Matrix.GeneralLinearGroup.det (k : GL (Fin P.a) (Formalism.MainNotions.StandardLatticesGL3.AE D)) * Formalism.MainNotions.StandardLatticesGL3.sgU D y) :
    P.W.Om k 1 P.e0 = ((P.W.chV'.f y ^ P.W.ep' : ℂˣ) : ℂ) • P.e0 := by sorry
