-- Prove2me | Theorems.hex_cc.hex_ef.Thm_GlobalTheory_UnitaryTrick_wedge_apply
-- name    : GlobalTheory.UnitaryTrick.wedge_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:27:08.067615+00:00
-- url     : https://prove2.me/theorems/ccefc524-a4f4-5559-8f5b-831690e137c3
-- title:
--   Unitary Trick: wedge apply
-- statement:
--   The Unitary Trick construction uses the wedge apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L140-L142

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

theorem GlobalTheory.UnitaryTrick.wedge_apply (ι : K → I) (g : K → I) :
    wedge ι g = det (of fun l j => (1 : Matrix I I ℂ) (g j) (ι l)) := by sorry
