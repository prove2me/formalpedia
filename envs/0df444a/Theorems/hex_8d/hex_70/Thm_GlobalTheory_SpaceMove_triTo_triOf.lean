-- Prove2me | Theorems.hex_8d.hex_70.Thm_GlobalTheory_SpaceMove_triTo_triOf
-- name    : GlobalTheory.SpaceMove.triTo_triOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:00:52.017651+00:00
-- url     : https://prove2.me/theorems/8d703edc-c85a-597f-a265-d33f588f06ca
-- title:
--   Space Move: tri To tri Of
-- statement:
--   The Space Move construction uses the tri To tri Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleTransportSameRanksConstants.lean#L211-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleTransportSameRanksConstants.lean#L211-L211

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SpaceMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Matrix
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.SpaceMove.triTo_triOf {T : Type} {A A' WW : HSp D} (X : TriM T A.gram A'.gram WW.gram) : triTo (triOf X) = X := by sorry
