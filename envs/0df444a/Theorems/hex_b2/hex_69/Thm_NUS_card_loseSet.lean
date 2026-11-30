-- Prove2me | Theorems.hex_b2.hex_69.Thm_NUS_card_loseSet
-- name    : NUS.card_loseSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:15:16.046488+00:00
-- url     : https://prove2.me/theorems/b2698e94-5edb-470e-8a71-7e80f58479ad
-- title:
--   NUS: card lose Set
-- statement:
--   The NUS construction uses the card lose Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L766-L769
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L766-L769

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.card_loseSet (R : Finset (Configuration V)) (σ ω : V → Bool) (u : V) :
    (loseSet R σ ω u).card
      = (coveredSet R σ ω).card - (coveredSet R σ (Function.update ω u false)).card := by sorry
