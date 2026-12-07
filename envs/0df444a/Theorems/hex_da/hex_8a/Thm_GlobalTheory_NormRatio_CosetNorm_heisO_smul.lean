-- Prove2me | Theorems.hex_da.hex_8a.Thm_GlobalTheory_NormRatio_CosetNorm_heisO_smul
-- name    : GlobalTheory.NormRatio.CosetNorm.heisO_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:22:48.219482+00:00
-- url     : https://prove2.me/theorems/da8a297a-0520-51f9-8dba-73d520fe6ee1
-- title:
--   Coset Norm: heis O smul
-- statement:
--   The Coset Norm construction uses the heis O smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaCosetIndicatorReadingNormSqEqVacuum.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaCosetIndicatorReadingNormSqEqVacuum.lean#L42-L45

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_e5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslation
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexStandardInfSkewThetaLatticeEqAbsNormPow
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewIdealLatticePointRationalNormKills
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_a1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCosetIndicatorReadingNormSqEqVacuum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_e2.hex_57.Thm_GlobalTheory_ThetaAllChar_heisO_smul
import Theorems.hex_ab.hex_e6.Thm_GlobalTheory_WeilChange_heisO_smul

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
open GlobalTheory GlobalTheory.NormRatio GlobalTheory.NormRatio.CosetNorm
open Formalism.MainNotions.TaylorLogMetric (VC tor0 La Iop U al YYl embV)
open Formalism.MainNotions.StandardLatticesGL3 (stdL pt La0 Wd wdPh Crv)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.NormRatio.CosetNorm.heisO_smul (x : WO S T) (c : ℂ) (f : WO S T → ℂ) : heisO ψ S T x (c • f) = c • heisO ψ S T x f := by sorry
