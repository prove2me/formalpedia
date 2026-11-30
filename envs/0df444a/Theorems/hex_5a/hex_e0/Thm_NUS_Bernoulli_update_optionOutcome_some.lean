-- Prove2me | Theorems.hex_5a.hex_e0.Thm_NUS_Bernoulli_update_optionOutcome_some
-- name    : NUS.Bernoulli.update_optionOutcome_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:20.743052+00:00
-- url     : https://prove2.me/theorems/5ae0fab3-1bcc-445b-ac46-9ad938d35e9e
-- title:
--   Bernoulli: update option Outcome some
-- statement:
--   The Bernoulli construction uses the update option Outcome some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L67-L72
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L67-L72

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.update_optionOutcome_some {i : Type*} [DecidableEq i] [DecidableEq (Option i)]
    (b : Bool) (a : i → Bool) (t : i) :
    Function.update (optionOutcome b a) (some t) false =
      optionOutcome b (Function.update a t false) := by sorry
