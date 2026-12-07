-- Prove2me | Theorems.hex_56.hex_0b.Thm_GlobalTheory_FinPl_Comm_t2Space_matrix_of_isNonarchimedeanLocalField
-- name    : GlobalTheory.FinPl.Comm.t2Space_matrix_of_isNonarchimedeanLocalField
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:18:40.615597+00:00
-- url     : https://prove2.me/theorems/560b0b67-333d-5601-a34d-dea43477b87d
-- title:
--   Comm: t2 Space matrix of is Nonarchimedean Local Field
-- statement:
--   The Comm construction uses the t2 Space matrix of is Nonarchimedean Local Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceMatrixOfIsNonarchimedeanLocalField.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceMatrixOfIsNonarchimedeanLocalField.lean#L66-L68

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem GlobalTheory.FinPl.Comm.t2Space_matrix_of_isNonarchimedeanLocalField : T2Space (Matrix n n' k) := by sorry
