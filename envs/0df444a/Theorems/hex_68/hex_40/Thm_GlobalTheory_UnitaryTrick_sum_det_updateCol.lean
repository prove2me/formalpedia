-- Prove2me | Theorems.hex_68.hex_40.Thm_GlobalTheory_UnitaryTrick_sum_det_updateCol
-- name    : GlobalTheory.UnitaryTrick.sum_det_updateCol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:48:57.402291+00:00
-- url     : https://prove2.me/theorems/68406e47-b9c7-5c74-ba56-72f09483273b
-- title:
--   Unitary Trick: sum det update Col
-- statement:
--   The Unitary Trick construction uses the sum det update Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L144-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L144-L153

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem GlobalTheory.UnitaryTrick.sum_det_updateCol (M A : Matrix K K ℂ) :
    ∑ i, det (M.updateCol i fun l => (A * M) l i) = trace A * det M := by sorry
