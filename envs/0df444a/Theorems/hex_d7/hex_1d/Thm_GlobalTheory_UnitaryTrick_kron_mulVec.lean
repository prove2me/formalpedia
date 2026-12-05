-- Prove2me | Theorems.hex_d7.hex_1d.Thm_GlobalTheory_UnitaryTrick_kron_mulVec
-- name    : GlobalTheory.UnitaryTrick.kron_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:48:49.767799+00:00
-- url     : https://prove2.me/theorems/d71dbda5-e2cf-567d-8aaf-c29996857521
-- title:
--   Unitary Trick: kron mul Vec
-- statement:
--   The Unitary Trick construction uses the kron mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L20-L24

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

theorem GlobalTheory.UnitaryTrick.kron_mulVec {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (u : X → ℂ) (w : Y → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun x => u x.1 * w x.2) = fun x => (A *ᵥ u) x.1 * (B *ᵥ w) x.2 := by sorry
