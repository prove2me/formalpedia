-- Prove2me | Theorems.hex_c8.hex_fe.Thm_GlobalTheory_Shin_TensorInd_trace_reindex_eq
-- name    : GlobalTheory.Shin.TensorInd.trace_reindex_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:10:48.682414+00:00
-- url     : https://prove2.me/theorems/c8fe5bea-d8dc-4163-9d00-93e1c415f5e1
-- title:
--   Tensor Ind: trace reindex eq
-- statement:
--   The Tensor Ind construction uses the trace reindex eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorInductionChar.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorInductionChar.lean#L16-L19

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_9f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_MatrixTraceIffIsCharacterOverSubfieldComplex
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorInductionChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.TensorInd
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.Shin.TensorInd.trace_reindex_eq {m : Type} [Fintype m] (e : n ≃ m) (A : Matrix n n ℂ) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by sorry
