-- Prove2me | Theorems.hex_d0.hex_08.Thm_GlobalTheory_PositionRel_word_cons
-- name    : GlobalTheory.PositionRel.word_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:10:37.862232+00:00
-- url     : https://prove2.me/theorems/d0089c2a-b1ba-5e15-a360-bd9227950c91
-- title:
--   Position Rel: word cons
-- statement:
--   The Position Rel construction uses the word cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L61-L63

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)

theorem GlobalTheory.PositionRel.word_cons {j : ℕ} (x : NC R S) (h : Fin j → NC R S) :
    word act (Fin.cons x h : Fin (j + 1) → NC R S) = act (eNC x) * word act h := by sorry
