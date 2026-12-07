-- Prove2me | Theorems.hex_78.hex_53.Thm_GlobalTheory_SepPer_leastSplitAuxiliaryPrime_le_absNorm_chosenPlace
-- name    : GlobalTheory.SepPer.leastSplitAuxiliaryPrime_le_absNorm_chosenPlace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:07:21.436554+00:00
-- url     : https://prove2.me/theorems/785392dc-96ed-598d-b442-dd08aadc0697
-- title:
--   Sep Per: least Split Auxiliary Prime le abs Norm chosen Place
-- statement:
--   The Sep Per construction uses the least Split Auxiliary Prime le abs Norm chosen Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L32-L40

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer

theorem GlobalTheory.SepPer.leastSplitAuxiliaryPrime_le_absNorm_chosenPlace {D : D7} {T : Type} {L : LevCh D T} (P : Places L) :
    q0 D ≤ Ideal.absNorm (P.w P.v0).asIdeal := by sorry
