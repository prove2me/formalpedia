-- Prove2me | Theorems.hex_d9.hex_18.Thm_GlobalTheory_ConjDict_cjOm_apply
-- name    : GlobalTheory.ConjDict.cjOm_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:56:13.507481+00:00
-- url     : https://prove2.me/theorems/d918eac6-e1b7-5419-9b13-a31dea2bd84a
-- title:
--   Conj Dict: cj Om apply
-- statement:
--   The Conj Dict construction uses the cj Om apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilDatumConjugationDictionaryRowGrid.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilDatumConjugationDictionaryRowGrid.lean#L20-L21

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumConjugationDictionaryRowGrid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.ConjDict
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ConjWeil
variable {D : D7}

theorem GlobalTheory.ConjDict.cjOm_apply {S T : HSp D} (om : Om (negSp S) T) (p : GA D S × GA D T) (f : WO S T → ℂ) :
    cjOm om p f = cj id (om (negGA S p.1, p.2) (cj id f)) := by sorry
