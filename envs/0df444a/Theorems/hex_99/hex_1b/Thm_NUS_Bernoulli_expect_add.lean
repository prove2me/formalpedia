-- Prove2me | Theorems.hex_99.hex_1b.Thm_NUS_Bernoulli_expect_add
-- name    : NUS.Bernoulli.expect_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:03:04.052512+00:00
-- url     : https://prove2.me/theorems/991bf2a3-2377-54ee-ae4b-4b2869b57e52
-- title:
--   Bernoulli: expect add
-- statement:
--   The Bernoulli construction uses the expect add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L223-L227
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L223-L227

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_add (θ : ℝ) (F G : (ι → Bool) → ℝ) :
    expect θ (fun ω => F ω + G ω) = expect θ F + expect θ G := by sorry
