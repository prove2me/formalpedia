-- Prove2me | Theorems.hex_db.hex_29.Thm_NUS_Bernoulli_var_reindexOutcome
-- name    : NUS.Bernoulli.var_reindexOutcome
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:30:17.887393+00:00
-- url     : https://prove2.me/theorems/db29c60f-067b-4d94-8190-7e15db338be0
-- title:
--   Bernoulli: var reindex Outcome
-- statement:
--   The Bernoulli construction uses the var reindex Outcome property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L110-L115
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L110-L115

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.var_reindexOutcome {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (θ : ℝ) (F : (a → Bool) → ℝ) :
    var θ F = var θ (fun w : b → Bool => F (reindexOutcome e w)) := by sorry
