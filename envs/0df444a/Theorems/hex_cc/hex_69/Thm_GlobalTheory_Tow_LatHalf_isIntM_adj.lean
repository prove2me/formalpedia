-- Prove2me | Theorems.hex_cc.hex_69.Thm_GlobalTheory_Tow_LatHalf_isIntM_adj
-- name    : GlobalTheory.Tow.LatHalf.isIntM_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:50:55.978758+00:00
-- url     : https://prove2.me/theorems/cc696ae2-dbc9-52c8-a41b-c6a7008921a0
-- title:
--   Lat Half: is Int M adj
-- statement:
--   The Lat Half construction uses the is Int M adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemLatIffIsIntM.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemLatIffIsIntM.lean#L76-L86

import Mathlib
import Definitions.hex_20.hex_64.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_BaseIntSet
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_d7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMapsIntegral
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLatIffIsIntM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open Formalism.IndefR.NX (ExpSet CoefLat)
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.Tow
noncomputable section
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.Tow GlobalTheory.Tow.LatHalf
variable {D : D7}
open GlobalTheory.ExportSeries.Model

theorem GlobalTheory.Tow.LatHalf.isIntM_adj (E : ExpSet D) {x : WO E.V E.W} (h : IsIntM (frMapO E.V E.W E.βV E.βW x)) :
    IsIntM (frMapAdj E.V E.W E.βV E.βW x) := by sorry
