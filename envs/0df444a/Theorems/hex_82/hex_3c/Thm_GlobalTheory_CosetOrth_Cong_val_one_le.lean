-- Prove2me | Theorems.hex_82.hex_3c.Thm_GlobalTheory_CosetOrth_Cong_val_one_le
-- name    : GlobalTheory.CosetOrth.Cong.val_one_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:03.944309+00:00
-- url     : https://prove2.me/theorems/823c88ff-8884-5a48-8a50-584f6172a353
-- title:
--   Cong: val one le
-- statement:
--   The Cong construction uses the val one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFinitePointCongrOneOfInvConjCongr.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFinitePointCongrOneOfInvConjCongr.lean#L82-L85

import Mathlib
import Definitions.hex_6f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpEqZeroOfHeisEigen
import Definitions.hex_42.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFinitePointCongrOneOfInvConjCongr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open GlobalTheory.CosetOrth
noncomputable section
open GlobalTheory GlobalTheory.CosetOrth GlobalTheory.CosetOrth.Cong
variable {D : D7}

theorem GlobalTheory.CosetOrth.Cong.val_one_le {n : ℕ} (i j : Fin n) (w : HeightOneSpectrum (𝓞 D.host.E)) :
    Valued.v ((1 : Matrix (Fin n) (Fin n) (FA D)) i j w) ≤ 1 := by sorry
