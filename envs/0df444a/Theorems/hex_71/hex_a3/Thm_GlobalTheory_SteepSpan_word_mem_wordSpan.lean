-- Prove2me | Theorems.hex_71.hex_a3.Thm_GlobalTheory_SteepSpan_word_mem_wordSpan
-- name    : GlobalTheory.SteepSpan.word_mem_wordSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:15:10.866871+00:00
-- url     : https://prove2.me/theorems/71a33873-7e38-5221-ada7-e19eeb6c1e36
-- title:
--   Steep Span: word mem word Span
-- statement:
--   The Steep Span construction uses the word mem word Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedModuleFiltrationExhaustive.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedModuleFiltrationExhaustive.lean#L22-L24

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

theorem GlobalTheory.SteepSpan.word_mem_wordSpan (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V) {k : ℕ} (g : Fin k → NC R S)
    {n : V} (hn : n ∈ N) : word act g n ∈ wordSpan act N := by sorry
