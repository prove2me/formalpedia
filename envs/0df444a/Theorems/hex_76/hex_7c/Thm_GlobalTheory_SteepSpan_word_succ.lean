-- Prove2me | Theorems.hex_76.hex_7c.Thm_GlobalTheory_SteepSpan_word_succ
-- name    : GlobalTheory.SteepSpan.word_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:15:11.345149+00:00
-- url     : https://prove2.me/theorems/767c3d22-98b6-5404-99ca-5e350a14521a
-- title:
--   Steep Span: word succ
-- statement:
--   The Steep Span construction uses the word succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedModuleFiltrationExhaustive.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedModuleFiltrationExhaustive.lean#L15-L17

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustive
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
open GlobalTheory GlobalTheory.SteepSpan
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SteepSpan.word_succ (act : Mat R S →ₗ[ℂ] Module.End ℂ V) {k : ℕ} (g : Fin (k + 1) → NC R S) :
    word act g = act (eNC (g 0)) * word act (fun i : Fin k => g i.succ) := by sorry
