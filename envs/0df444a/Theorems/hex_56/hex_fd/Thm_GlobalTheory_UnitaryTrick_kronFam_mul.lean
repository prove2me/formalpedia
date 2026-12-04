-- Prove2me | Theorems.hex_56.hex_fd.Thm_GlobalTheory_UnitaryTrick_kronFam_mul
-- name    : GlobalTheory.UnitaryTrick.kronFam_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:13.585672+00:00
-- url     : https://prove2.me/theorems/56fd1d51-2971-5dd5-9688-ea2f8f8fa8bf
-- title:
--   Unitary Trick: kron Fam mul
-- statement:
--   The Unitary Trick construction uses the kron Fam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L92-L95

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

theorem GlobalTheory.UnitaryTrick.kronFam_mul (A B : K → Matrix I I ℂ) : kronFam A * kronFam B = kronFam (A * B) := by sorry
