-- Prove2me | Theorems.hex_d5.hex_dd.Thm_GlobalTheory_FinPl_Comm_ite_mem_SB
-- name    : GlobalTheory.FinPl.Comm.ite_mem_SB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:18:55.015379+00:00
-- url     : https://prove2.me/theorems/d5dd75a3-c345-597f-a82b-0a98a613bbec
-- title:
--   Comm: ite mem SB
-- statement:
--   The Comm construction uses the ite mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceMatrixOfIsNonarchimedeanLocalField.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceMatrixOfIsNonarchimedeanLocalField.lean#L43-L53

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IndicatorFunctionIdentity
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.IndefiniteRowSideFullHecke.IndicatorFunctionIdentity
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (InDual)
open scoped Pointwise Topology
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] [T2Space X]
open Classical

theorem GlobalTheory.FinPl.Comm.ite_mem_SB {P : X → Prop} (hK : IsCompact {x | P x}) (ho : IsOpen {x | P x}) :
    (fun x => if P x then (1 : ℂ) else 0) ∈ SB X := by sorry
