-- Prove2me | Theorems.hex_79.hex_46.Thm_GlobalTheory_PositionRel_filt_word
-- name    : GlobalTheory.PositionRel.filt_word
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:44:11.921025+00:00
-- url     : https://prove2.me/theorems/79465545-1d6e-52f3-9012-3dae2368e9b7
-- title:
--   Position Rel: filt word
-- statement:
--   The Position Rel construction uses the filt word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L98-L105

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

theorem GlobalTheory.PositionRel.filt_word {m : ℕ} : ∀ {j : ℕ} (h : Fin j → NC R S), ∀ v ∈ filt act N m, word act h v ∈ filt act N (m + j) := by sorry
