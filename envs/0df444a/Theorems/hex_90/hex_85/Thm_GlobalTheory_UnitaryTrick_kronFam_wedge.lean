-- Prove2me | Theorems.hex_90.hex_85.Thm_GlobalTheory_UnitaryTrick_kronFam_wedge
-- name    : GlobalTheory.UnitaryTrick.kronFam_wedge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:27:05.558209+00:00
-- url     : https://prove2.me/theorems/90857877-9235-5a8a-96ab-b0157e5d5fc8
-- title:
--   Unitary Trick: kron Fam wedge
-- statement:
--   The Unitary Trick construction uses the kron Fam wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L132-L134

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

theorem GlobalTheory.UnitaryTrick.kronFam_wedge (ι : K → I) (A : K → Matrix I I ℂ) (g : K → I) :
    (kronFam A *ᵥ wedge ι) g = det (of fun l j => A j (g j) (ι l)) := by sorry
