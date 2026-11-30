-- Prove2me | Theorems.hex_c4.hex_1a.Thm_GlobalTheory_ExtremalGen_lie_apply
-- name    : GlobalTheory.ExtremalGen.lie_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:34:36.479099+00:00
-- url     : https://prove2.me/theorems/c41a9175-c186-57e0-a2fc-67f1c98b634e
-- title:
--   Extremal Gen: lie apply
-- statement:
--   The Extremal Gen construction uses the lie apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMatrixUnitStableSubspaceOfExtremal.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMatrixUnitStableSubspaceOfExtremal.lean#L53-L56

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_b0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixUnitStableSubspaceOfExtremal
import Theorems.hex_7e.hex_2e.Thm_GlobalTheory_TensorHW_diag_comm
import Theorems.hex_00.hex_08.Thm_GlobalTheory_TensorHW_lie_apply
import Theorems.hex_53.hex_73.Thm_GlobalTheory_TensorHW_mem_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExtremalGen
open GlobalTheory.TensorHW (mem_wt diag_comm)
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ExtremalGen.lie_apply {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsLieAct act) (Y Z : Mat p q) (y : V) :
    act Y (act Z y) = act Z (act Y y) + act (Y * Z - Z * Y) y := by sorry
