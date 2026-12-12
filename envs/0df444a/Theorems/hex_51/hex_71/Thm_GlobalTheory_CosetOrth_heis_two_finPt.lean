-- Prove2me | Theorems.hex_51.hex_71.Thm_GlobalTheory_CosetOrth_heis_two_finPt
-- name    : GlobalTheory.CosetOrth.heis_two_finPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:51:28.018952+00:00
-- url     : https://prove2.me/theorems/517188a5-eef9-5807-9bd3-f8e50391b13e
-- title:
--   Coset Orth: heis two fin Pt
-- statement:
--   The Coset Orth construction uses the heis two fin Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetVectorOrthogonalTranslateFinitePoint.lean#L103-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetVectorOrthogonalTranslateFinitePoint.lean#L103-L120

import Mathlib
import Definitions.hex_6f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpEqZeroOfHeisEigen
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslationStatement
import Definitions.hex_06.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerStandardToSkewMemThetaSpace
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulConjSmul
import Definitions.hex_7f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpace
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartRationalTensorZeroAtPrimeIffPlaceIdem
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRationalHomPointsIdealCompletionStatement
import Definitions.hex_20.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIntegralCompletedHomLatticeStatement
import Definitions.hex_5e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfCompletedLatticeSelfDualRankOneStatement
import Definitions.hex_42.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharTraceUnitBlockTrivialOfMovesStatement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedOneSubLeOfMovesIdealCompletionStatement
import Definitions.hex_b8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedFiniteUnitaryLeOneOffOpenSubsetStatement
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealIntegralFiniteAdelesOfMemCompletionStatement
import Definitions.hex_74.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePlaceValuationCountUnderStatement
import Definitions.hex_9d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFinitePointCongrOneOfInvConjCongrStatement
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVectorOrthogonalTranslateFinitePoint
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open scoped nonZeroDivisors
open Formalism.MainNotions.TaylorLogMetric (VC tor0 Th La Iop YYl U al)
open Formalism.MainNotions.StandardLatticesGL3 (stdL pt Wd wdPh La0)
open GlobalTheory.SplitScalar
noncomputable section
open GlobalTheory GlobalTheory.CosetOrth
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {a d : ℕ} {hS : S.rank = a} {hT : T.rank = d}
  {δ : ℂ} {r : D.host.E}

theorem GlobalTheory.CosetOrth.heis_two_finPt (h : Setup ψ θ S T ⊤ δ r) {L L'} {G : VC D a d → ℂ} (hG : G ∈ Th D (tor0 D ⊤ δ) L L')
    {f : WO S T → ℂ} (hf : Reads ψ θ hS hT ⊤ δ r G f) {z : Matrix (Fin d) (Fin a) D.host.E} (hz : z ∈ YYl D L L') :
    heisO ψ S T (2 • finPt hS hT r z) f = f := by sorry
