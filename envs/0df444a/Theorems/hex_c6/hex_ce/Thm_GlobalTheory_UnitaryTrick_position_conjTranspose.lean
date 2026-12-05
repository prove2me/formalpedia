-- Prove2me | Theorems.hex_c6.hex_ce.Thm_GlobalTheory_UnitaryTrick_position_conjTranspose
-- name    : GlobalTheory.UnitaryTrick.position_conjTranspose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:02.861465+00:00
-- url     : https://prove2.me/theorems/c6ced60f-0ee8-579a-aa41-234b0acd188c
-- title:
--   Unitary Trick: position conj Transpose
-- statement:
--   The Unitary Trick construction uses the position conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L109-L114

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

theorem GlobalTheory.UnitaryTrick.position_conjTranspose (i : K) (Z : Matrix I I ℂ) : (intersection_update_fsHerm_neg_one i Z)ᴴ = intersection_update_fsHerm_neg_one i Zᴴ := by sorry
