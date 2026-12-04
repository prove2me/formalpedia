-- Prove2me | Theorems.hex_9b.hex_61.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriMembership_absF_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership.absF_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:02.429071+00:00
-- url     : https://prove2.me/theorems/9b61199a-62e8-5f15-ae6f-ddb2017efa08
-- title:
--   Iwahori Membership: abs F one
-- statement:
--   The Iwahori Membership construction uses the abs F one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/OppositeColumnLifts.lean#L229-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/OppositeColumnLifts.lean#L229-L235

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_84.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OppositeColumnLifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership.absF_one : absF (1 : (AE D)ˣ) = 1 := by sorry
