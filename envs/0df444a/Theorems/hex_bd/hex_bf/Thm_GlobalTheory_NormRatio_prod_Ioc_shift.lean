-- Prove2me | Theorems.hex_bd.hex_bf.Thm_GlobalTheory_NormRatio_prod_Ioc_shift
-- name    : GlobalTheory.NormRatio.prod_Ioc_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T07:13:35.638528+00:00
-- url     : https://prove2.me/theorems/bdbf2366-385d-5fde-aac3-c0ca254bf6f2
-- title:
--   Norm Ratio: prod Ioc shift
-- statement:
--   The Norm Ratio construction uses the prod Ioc shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIndexLocalNormNormalizingFactorEqPartial.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIndexLocalNormNormalizingFactorEqPartial.lean#L58-L66

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_2b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainTwistPlacesSplitUnramifiedQuotients
import Definitions.hex_af.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistEulerFactorsRestoreNormalizingFactor
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBlockLevel
import Definitions.hex_9d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIndexLocalNormNormalizingFactorEqPartial
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_b8.Thm_Formalism_FourierDecayAlt_P_Sz5_prod_Ioc_shift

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
noncomputable section
open GlobalTheory GlobalTheory.NormRatio

theorem GlobalTheory.NormRatio.prod_Ioc_shift {M : Type} [CommMonoid M] (g : ℕ → M) (a a' : ℕ) :
    ∏ n ∈ Finset.Ioc a' (a + a'), g n = ∏ i ∈ Finset.Icc 1 a, g (a' + i) := by sorry
