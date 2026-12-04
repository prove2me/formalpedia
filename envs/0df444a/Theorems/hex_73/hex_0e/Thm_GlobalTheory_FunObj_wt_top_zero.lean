-- Prove2me | Theorems.hex_73.hex_0e.Thm_GlobalTheory_FunObj_wt_top_zero
-- name    : GlobalTheory.FunObj.wt_top_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:31.894809+00:00
-- url     : https://prove2.me/theorems/730e5c41-c1cf-5ff2-be34-aea22fc8f29c
-- title:
--   Fun Obj: wt top zero
-- statement:
--   The Fun Obj construction uses the wt top zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KernelNormConstantSpec.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KernelNormConstantSpec.lean#L78-L84

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)

theorem GlobalTheory.FunObj.wt_top_zero (h : (G.V (.top 0)).rank = rankP D D.R.m) (τ : D.what₂.Tau) (a : Fin (G.V (.top 0)).rank) :
    (wt G (.top 0) τ).w a = (La D sc.cGap τ).w (Fin.cast h a) := by sorry
