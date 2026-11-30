-- Prove2me | Theorems.hex_81.hex_67.Thm_NUS_Bernoulli_switchEnergy_reindexOutcome
-- name    : NUS.Bernoulli.switchEnergy_reindexOutcome
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:30:21.828736+00:00
-- url     : https://prove2.me/theorems/8167bbac-6dce-4050-918b-c83d7e378051
-- title:
--   Bernoulli: switch Energy reindex Outcome
-- statement:
--   The Bernoulli construction uses the switch Energy reindex Outcome property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L128-L137
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L128-L137

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.switchEnergy_reindexOutcome {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (F : (a → Bool) → ℝ) (w : b → Bool) :
    (∑ u : b, (F (reindexOutcome e w) -
        F (reindexOutcome e (Function.update w u false))) ^ 2) =
      ∑ t : a, (F (reindexOutcome e w) -
        F (Function.update (reindexOutcome e w) t false)) ^ 2 := by sorry
