-- Prove2me | Theorems.hex_c5.hex_3d.Thm_NUS_Bernoulli_wt_reindexOutcome
-- name    : NUS.Bernoulli.wt_reindexOutcome
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:29:36.070241+00:00
-- url     : https://prove2.me/theorems/c53d6a8d-ae9f-4e0a-839a-b1ba80d83c8a
-- title:
--   Bernoulli: wt reindex Outcome
-- statement:
--   The Bernoulli construction uses the wt reindex Outcome property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L90-L94
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L90-L94

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.wt_reindexOutcome {a b : Type*} [Fintype a] [Fintype b]
    (e : a ≃ b) (θ : ℝ) (w : b → Bool) :
    wt θ (reindexOutcome e w) = wt θ w := by sorry
