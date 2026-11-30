-- Prove2me | Theorems.hex_d5.hex_cf.Thm_NUS_Bernoulli_update_optionOutcome_none
-- name    : NUS.Bernoulli.update_optionOutcome_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:34.348789+00:00
-- url     : https://prove2.me/theorems/d5cfc67a-8d62-42b0-a909-fe0ac3e45258
-- title:
--   Bernoulli: update option Outcome none
-- statement:
--   The Bernoulli construction uses the update option Outcome none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L61-L65
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L61-L65

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.update_optionOutcome_none {i : Type*} [DecidableEq i] [DecidableEq (Option i)]
    (b : Bool) (a : i → Bool) :
    Function.update (optionOutcome b a) none false = optionOutcome false a := by sorry
