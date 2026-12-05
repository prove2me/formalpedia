-- Prove2me | Theorems.hex_6c.hex_86.Thm_GlobalTheory_OriginBox_aaElt_eq
-- name    : GlobalTheory.OriginBox.aaElt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:53:16.630267+00:00
-- url     : https://prove2.me/theorems/6c869d18-ddda-5f97-a940-570c2e0d7281
-- title:
--   Origin Box: aa Elt eq
-- statement:
--   The Origin Box construction uses the aa Elt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OriginDatumValueHalfIntegerPowPlaceAA.lean#L106-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OriginDatumValueHalfIntegerPowPlaceAA.lean#L106-L128

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetSetOfLe
import Definitions.hex_1b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorMoveArgsOriginEqBoxIndicatorStatement
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingCharacterPhaseOriginValuationLeBoxStatement
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsOriginBoxValueExponentLeStatement
import Definitions.hex_11.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginDatumValueHalfIntegerPowPlaceAA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.OriginBox
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
variable {D : D7}

theorem GlobalTheory.OriginBox.aaElt_eq (w : Pl D.host.E) (j : ℕ) :
    aaElt w j = colDiag (bareGrid w) (unifAt w) (FractionalIdeal.count D.host.E w D.host.AA)
      (FractionalIdeal.count D.host.E w D.host.AAbar) j := by sorry
